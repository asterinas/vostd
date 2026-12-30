// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;
use vstd_extra::ownership::Inv;

/// An enum that holds either an `L` or an `R`, but never both.
///
/// The `Left` and `Right` names originate from Haskell's `Either` type
/// (see <https://hackage.haskell.org/package/base/docs/Data-Either.html>);
/// they carry no inherent meaning, and it is up to the user to decide
/// what each variant means.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Either<L, R> {
    /// Contains the left value
    Left(L),
    /// Contains the right value
    Right(R),
}

verus! {

impl<L: Inv, R: Inv> Inv for Either<L, R> {
    open spec fn inv(self) -> bool {
        match self {
            Self::Left(left) => left.inv(),
            Self::Right(right) => right.inv(),
        }
    }
}

} // verus!
impl<L, R> Either<L, R> {
    /// Converts to the left value, if any.
    #[verus_verify(dual_spec)]
    pub fn left(self) -> Option<L> {
        match self {
            Self::Left(left) => Some(left),
            Self::Right(_) => None,
        }
    }

    /// Converts to the right value, if any.
    #[verus_verify(dual_spec)]
    pub fn right(self) -> Option<R> {
        match self {
            Self::Left(_) => None,
            Self::Right(right) => Some(right),
        }
    }

    /// Returns true if the left value is present.
    #[verus_verify(dual_spec, open)]
    #[verus_spec(returns self.is_left())]
    pub fn is_left(&self) -> bool {
        matches!(self, Self::Left(_))
    }

    /// Returns true if the right value is present.
    #[verus_verify(dual_spec, open)]
    #[verus_spec(returns self.is_right())]
    pub fn is_right(&self) -> bool {
        matches!(self, Self::Right(_))
    }

    // TODO: Add other utility methods (e.g. `as_ref`, `as_mut`) as needed.
    // As a good reference, check what methods `Result` provides.
}
