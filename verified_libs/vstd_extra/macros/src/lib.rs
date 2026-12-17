use proc_macro::TokenStream;
use quote::{format_ident, quote};
use syn::{
    Attribute, Error, Fields, Ident, ItemStruct, Meta, Token, Visibility,
    parse::{Parse, ParseStream},
    parse_macro_input,
};

mod keyword {
    syn::custom_keyword!(private);
    syn::custom_keyword!(only_marked);
    syn::custom_keyword!(name);
}

fn accessor_attr<'a>(attrs: &'a [Attribute], name: &str) -> syn::Result<Option<&'a Attribute>> {
    let mut matches = attrs.iter().filter(|attr| attr.path().is_ident(name));
    let first = matches.next();
    if let Some(duplicate) = matches.next() {
        return Err(Error::new_spanned(
            duplicate,
            format!("duplicate {name} attribute"),
        ));
    }
    Ok(first)
}

fn parse_visibility(input: ParseStream<'_>) -> syn::Result<Option<Visibility>> {
    let visibility = if input.peek(keyword::private) {
        input.parse::<keyword::private>()?;
        Some(Visibility::Inherited)
    } else if input.peek(Token![pub]) {
        Some(input.parse()?)
    } else {
        None
    };
    if visibility.is_some() && !input.is_empty() {
        input.parse::<Token![,]>()?;
    }
    Ok(visibility)
}

#[derive(Default)]
struct AccessorOptions {
    visibility: Option<Visibility>,
    only_marked: bool,
}

impl Parse for AccessorOptions {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let visibility = parse_visibility(input)?;
        let only_marked = !input.is_empty();
        if only_marked {
            input.parse::<keyword::only_marked>()?;
        }
        Ok(Self {
            visibility,
            only_marked,
        })
    }
}

#[derive(Default)]
struct FieldOptions {
    visibility: Option<Visibility>,
    name: Option<Ident>,
}

impl Parse for FieldOptions {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let visibility = parse_visibility(input)?;
        let name = if input.is_empty() {
            None
        } else {
            input.parse::<keyword::name>()?;
            input.parse::<Token![=]>()?;
            Some(input.parse()?)
        };
        Ok(Self { visibility, name })
    }
}

/// Generates a `pub closed spec fn` for each named field.
/// For exec structs, `field: T` generates `field_spec(self) -> T`.
/// For ghost and tracked structs, it generates `field(self) -> T`.
/// Apply this derive to a named-field struct inside `verus!` or below `#[verus_verify]`.
/// Set the struct-wide default with `#[spec_accessors(private)]` or
/// `#[spec_accessors(pub(crate))]`.
/// If any field has `#[spec_accessor]`, only marked fields get accessors.
/// Override visibility with `#[spec_accessor(private)]` or `#[spec_accessor(pub(crate))]`.
/// Use `#[spec_accessor(name = method)]` to rename an accessor. Put visibility first
/// when combining both options, as in `#[spec_accessor(pub(super), name = method)]`.
/// If all marked fields can be disabled by `cfg`, use `#[spec_accessors(only_marked)]`
/// or `#[spec_accessors(pub(crate), only_marked)]` to keep selection explicit.
/// Field documentation is copied to its accessor.
///
/// ```ignore
/// use vstd::prelude::*;
/// use vstd_extra::prelude::*;
///
/// verus! {
///     #[derive(SpecAccessors)]
///     pub ghost struct Pair<T> {
///         #[spec_accessor]
///         first: T,
///         second: T,
///     }
/// }
/// ```
#[proc_macro_derive(SpecAccessors, attributes(spec_accessors, spec_accessor))]
pub fn derive_spec_accessors(input: TokenStream) -> TokenStream {
    let item = parse_macro_input!(input as ItemStruct);
    expand_spec_accessors(item)
        .unwrap_or_else(Error::into_compile_error)
        .into()
}

fn expand_spec_accessors(item: ItemStruct) -> syn::Result<proc_macro2::TokenStream> {
    let Fields::Named(named_fields) = &item.fields else {
        return Err(Error::new_spanned(
            &item,
            "SpecAccessors requires a struct with named fields",
        ));
    };

    if let Some(attr) = accessor_attr(&item.attrs, "spec_accessor")? {
        return Err(Error::new_spanned(attr, "spec_accessor belongs on a field"));
    }
    let AccessorOptions {
        visibility,
        only_marked,
    } = accessor_attr(&item.attrs, "spec_accessors")?
        .map(Attribute::parse_args)
        .transpose()?
        .unwrap_or_default();
    let visibility = visibility.unwrap_or_else(|| syn::parse_quote!(pub));

    // `verus!` lowers struct modes to these attributes before running derives.
    let is_ghost_or_tracked = item.attrs.iter().any(|attr| {
        let path = &attr.path().segments;
        path.len() == 2
            && path[0].ident == "verus"
            && path[1].ident == "internal"
            && attr
                .parse_args::<Ident>()
                .is_ok_and(|mode| mode == "spec" || mode == "proof")
    });
    let name = &item.ident;
    let (impl_generics, type_generics, where_clause) = item.generics.split_for_impl();
    // Rust strips cfg-disabled fields before running the derive.
    let fields = named_fields
        .named
        .iter()
        .map(|field| {
            if let Some(attr) = accessor_attr(&field.attrs, "spec_accessors")? {
                return Err(Error::new_spanned(attr, "use spec_accessor on a field"));
            }
            Ok((field, accessor_attr(&field.attrs, "spec_accessor")?))
        })
        .collect::<syn::Result<Vec<_>>>()?;
    let only_marked = only_marked || fields.iter().any(|(_, attr)| attr.is_some());
    let mut accessors = Vec::new();
    for (field, attr) in fields {
        if only_marked && attr.is_none() {
            continue;
        }
        let field_name = field.ident.as_ref().expect("named field");
        let options: FieldOptions = attr
            .filter(|attr| !matches!(attr.meta, Meta::Path(_)))
            .map(Attribute::parse_args)
            .transpose()?
            .unwrap_or_default();
        let accessor_visibility = options.visibility.as_ref().unwrap_or(&visibility);
        let accessor_name = match options.name {
            Some(name) => name,
            None if is_ghost_or_tracked => field_name.clone(),
            None => format_ident!("{}_spec", field_name),
        };
        let ty = &field.ty;
        let docs = field
            .attrs
            .iter()
            .filter(|attr| attr.path().is_ident("doc"));
        accessors.push(quote! {
            #(#docs)*
            #accessor_visibility closed spec fn #accessor_name(self) -> #ty {
                self.#field_name
            }
        });
    }

    Ok(quote! {
        ::vstd::prelude::verus! {
            impl #impl_generics #name #type_generics #where_clause {
                #(#accessors)*
            }
        }
    })
}
