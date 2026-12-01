#[test]
fn pod_layout() {
    let tests = trybuild::TestCases::new();
    tests.pass("tests/ui/no_padding.rs");
    tests.compile_fail("tests/ui/struct_padding.rs");
    tests.compile_fail("tests/ui/union_padding.rs");
    tests.compile_fail("tests/ui/generic_padding.rs");
}
