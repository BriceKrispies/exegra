mod replay {
    #[test]
    fn is_deterministic() {
        assert_eq!(ledger_core::transfer(3, 0, 1), ledger_core::transfer(3, 0, 1));
    }
}
