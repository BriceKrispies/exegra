use ledger_core::transfer;

// @evidence ledger-total-kept
#[test]
fn a_transfer_keeps_the_total() {
    let (a, b) = transfer(10, 5, 3).unwrap();
    assert_eq!(a + b, 15);
}

// @evidence ledger-overdraft-refused
// The fixture's recorded run has this one failing.
#[test]
#[should_panic(expected = "never")]
fn an_overdraft_is_refused() {
    assert!(transfer(1, 0, 2).is_none());
}

#[test]
#[ignore]
fn later() {}

// @evidence ledger-total-kept
fn not_a_test() {}
