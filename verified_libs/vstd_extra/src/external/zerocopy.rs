// SPDX-License-Identifier: MPL-2.0
//! External specification for zerocopy's default `IntoBytes::as_bytes`.
/// Instantiates the byte representation model in a private module alongside the audited types.
///
/// Each listed type must have a fixed layout, initialized bytes determined by its value,
/// and the derived `IntoBytes` and `Immutable` implementations. In zerocopy 0.8.66 the
/// default method borrows `size_of_val(self)` bytes at the address of `self`.
#[macro_export]
macro_rules! trusted_zerocopy_as_bytes {
    ($module:ident, $($ty:ident),+ $(,)?) => {
        mod $module {
            use super::{ $($ty),+ };
            use ::vstd::prelude::*;

            verus! {
                pub uninterp spec fn object_bytes<T: ?Sized>(value: &T) -> Seq<u8>;

                #[verifier::external_trait_specification]
                pub unsafe trait ExImmutable {
                    type ExternalTraitSpecificationFor: ::zerocopy::Immutable;
                }

                #[verifier::external_trait_specification]
                #[verifier::external_trait_extension(IntoBytesSpec via IntoBytesSpecImpl)]
                pub unsafe trait ExIntoBytes {
                    type ExternalTraitSpecificationFor: ::zerocopy::IntoBytes;

                    open spec fn audited_size_of(&self) -> Option<nat> {
                        None
                    }

                    fn as_bytes(&self) -> (bytes: &[u8]) where Self: ::zerocopy::Immutable
                        requires self.audited_size_of() is Some,
                        ensures
                            bytes@ == object_bytes(self),
                            Some(bytes@.len()) == self.audited_size_of(),
                        opens_invariants none
                        no_unwind;
                }

                $(
                    #[verifier::assume_external_impl]
                    impl IntoBytesSpecImpl for $ty {
                        open spec fn audited_size_of(&self) -> Option<nat> {
                            Some(::vstd::layout::size_of::<Self>())
                        }
                    }
                )+
            }
        }
    };
}
