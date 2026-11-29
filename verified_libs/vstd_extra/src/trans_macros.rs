#[macro_export]
macro_rules! debug_assert {
    ($cond:expr) => {
        #[cfg(debug_assertions)]
        if !($cond) {
            ::core::panic!("")
        }
    };
    ($cond:expr, $msg:literal) => {
        #[cfg(debug_assertions)]
        if !($cond) {
            ::core::panic!("")
        }
    };
}

#[macro_export]
macro_rules! debug_assert_eq {
    ($l:expr, $r:expr) => {
        #[cfg(debug_assertions)]
        if ($l != $r) {
            ::core::panic!("")
        }
    };
}
