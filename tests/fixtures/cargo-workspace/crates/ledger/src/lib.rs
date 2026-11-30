//! A generic two-account ledger used as a fixture for cargo test evidence.

pub fn transfer(from: i64, to: i64, amount: i64) -> Option<(i64, i64)> {
    if amount > from {
        return None;
    }
    Some((from - amount, to + amount))
}

#[cfg(test)]
mod tests {
    #[test]
    fn parses() {
        assert_eq!(super::transfer(5, 0, 5), Some((0, 5)));
    }
}
