//! This crate provides a procedural macro for deriving the `Pod` trait defined in `pod-rs`.
use proc_macro2::{Ident, TokenStream};
use quote::quote;
use syn::{
    parse_macro_input, Attribute, Data, DataStruct, DataUnion, DeriveInput, Fields, Generics,
};

/// Deriving [`Pod`] trait for a struct or union.
///
/// When deriving the `Pod` trait,
/// this macro performs a safety check because the `Pod` trait is marked as unsafe.
/// For structs and unions,
/// the macro checks that the struct has a valid repr attribute (e.g., `repr(C)`, `repr(u8)`),
/// and each field is of `Pod` type.
/// Structs must not contain padding, and every union field must fill the entire union.
/// Generic structs are supported only when they have one field and no explicit
/// alignment; generic unions are not supported.
/// Enums cannot implement the `Pod` trait.
///
/// If you want to implement `Pod`
/// for a struct or union with fields that are not of Pod type,
/// you can implement it unsafely and perform the necessary checks manually.
///
/// [`Pod`]: https://docs.rs/pod-rs/latest/ostd_pod/trait.Pod.html
#[proc_macro_derive(Pod)]
pub fn derive_pod(input_token: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let input = parse_macro_input!(input_token as DeriveInput);
    expand_derive_pod(input).into()
}

const ALLOWED_REPRS: [&'static str; 11] = [
    "C", "u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "usize", "isize",
];

fn expand_derive_pod(input: DeriveInput) -> TokenStream {
    let attrs = input.attrs;
    let ident = input.ident;
    let generics = input.generics;
    match input.data {
        Data::Struct(data_struct) => impl_pod_for_struct(data_struct, generics, ident, attrs),
        Data::Union(data_union) => impl_pod_for_union(data_union, generics, ident, attrs),
        Data::Enum(_) => panic!(
            "Trying to derive `Pod` trait for enum may be unsound. Use `TryFromInt` instead."
        ),
    }
}

fn impl_pod_for_struct(
    data_struct: DataStruct,
    mut generics: Generics,
    ident: Ident,
    attrs: Vec<Attribute>,
) -> TokenStream {
    if !has_valid_repr(&attrs) {
        panic!("{} has invalid repr to implement Pod", ident.to_string());
    }
    let DataStruct { fields, .. } = data_struct;
    let fields = match fields {
        Fields::Named(fields_named) => fields_named.named,
        Fields::Unnamed(fields_unnamed) => fields_unnamed.unnamed,
        Fields::Unit => panic!("derive pod does not work for struct with unit field"),
    };

    let trait_tokens = pod_trait_tokens();

    // A single-field C-layout struct has its field's size, unless repr(align)
    // adds tail padding. Other generic layouts cannot be checked here without
    // knowing their type and const arguments.
    let padding_check = if generics.params.is_empty() {
        let field_tys = fields.iter().map(|field| &field.ty);
        quote! {
            const _: () = ::core::assert!(
                ::core::mem::size_of::<#ident>() == 0usize #(+ ::core::mem::size_of::<#field_tys>())*,
                "deriving `Pod` for a struct with padding bytes",
            );
        }
    } else if fields.len() == 1 && !has_repr_align(&attrs) {
        quote! {}
    } else {
        return syn::Error::new_spanned(
            &ident,
            "deriving `Pod` for a generic struct requires exactly one field and no repr(align)",
        )
        .to_compile_error();
    };

    for field in fields {
        let field_ty = field.ty;
        generics
            .make_where_clause()
            .predicates
            .push(syn::parse_quote!(#field_ty: #trait_tokens));
    }
    let (impl_generics, type_generics, where_clause) = generics.split_for_impl();
    quote! {
        #padding_check
        #[automatically_derived]
        unsafe impl #impl_generics #trait_tokens for #ident #type_generics #where_clause {}
    }
}

fn impl_pod_for_union(
    data_union: DataUnion,
    mut generics: Generics,
    ident: Ident,
    attrs: Vec<Attribute>,
) -> TokenStream {
    if !has_valid_repr(&attrs) {
        panic!("{} has invalid repr to implement Pod", ident.to_string());
    }
    if !generics.params.is_empty() {
        return syn::Error::new_spanned(
            &ident,
            "deriving `Pod` for a generic union is not supported",
        )
        .to_compile_error();
    }
    let fields = data_union.fields.named;
    let trait_tokens = pod_trait_tokens();

    // Initializing any field must initialize every byte of the union.
    let field_tys = fields.iter().map(|field| &field.ty);
    let padding_check = quote! {
        const _: () = {
            #(::core::assert!(
                ::core::mem::size_of::<#ident>() == ::core::mem::size_of::<#field_tys>(),
                "deriving `Pod` for a union with padding bytes",
            );)*
        };
    };
    for field in fields {
        let field_ty = field.ty;
        generics
            .make_where_clause()
            .predicates
            .push(syn::parse_quote!(#field_ty: #trait_tokens));
    }
    let (impl_generics, type_generics, where_clause) = generics.split_for_impl();
    quote! {
        #padding_check
        #[automatically_derived]
        unsafe impl #impl_generics #trait_tokens for #ident #type_generics #where_clause {}
    }
}

fn has_valid_repr(attrs: &[Attribute]) -> bool {
    for attr in attrs {
        if let Some(ident) = attr.path.get_ident() {
            if "repr" == ident.to_string().as_str() {
                let repr = attr.tokens.to_string();
                let repr = repr.replace("(", "").replace(")", "");
                let reprs = repr
                    .split(",")
                    .map(|one_repr| one_repr.trim())
                    .collect::<Vec<_>>();
                if let Some(_) = ALLOWED_REPRS.iter().position(|allowed_repr| {
                    reprs
                        .iter()
                        .position(|one_repr| one_repr == allowed_repr)
                        .is_some()
                }) {
                    return true;
                }
            }
        }
    }
    false
}

fn has_repr_align(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        if !attr.path.is_ident("repr") {
            return false;
        }
        match attr.parse_meta() {
            Ok(syn::Meta::List(list)) => list.nested.iter().any(|meta| {
                matches!(meta, syn::NestedMeta::Meta(syn::Meta::List(list)) if list.path.is_ident("align"))
            }),
            // Let rustc diagnose malformed reprs, but do not skip the layout check.
            _ => true,
        }
    })
}

fn pod_trait_tokens() -> TokenStream {
    let package_name = std::env::var("CARGO_PKG_NAME").unwrap();

    // Only `ostd` and the unit test in `ostd-pod` depend on `Pod` fro `ostd-pod`,
    // other crates depend on `Pod` re-exported from ostd.
    if package_name.as_str() == "ostd" || package_name.as_str() == "ostd-pod" {
        quote! {
            ::ostd_pod::Pod
        }
    } else {
        quote! {
            ::ostd::Pod
        }
    }
}
