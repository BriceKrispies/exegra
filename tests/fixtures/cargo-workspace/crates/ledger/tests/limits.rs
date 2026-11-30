// @evidence ledger-overdraft-refused
#[test]
fn a_transfer_above_the_balance_is_refused() {
    assert!(ledger_core::transfer(1, 0, 2).is_none());
}
