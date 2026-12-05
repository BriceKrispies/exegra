import { useEffect, useMemo, useState } from "react";
import type { Loan } from "../model";

type Props = { loans: Loan[]; today: number; onReturn: (bookId: string) => void };

export function LoanList({ loans, today, onReturn }: Props) {
  const [filter, setFilter] = useState("");
  const [count, setCount] = useState(0);
  const shown = useMemo(() => loans.filter((l) => l.member.includes(filter)), [loans, filter]);

  useEffect(() => {
    setCount(shown.length);
  }, [shown]);

  if (shown.length === 0) {
    return <p className="empty">No loans</p>;
  }
  return (
    <div>
      <input value={filter} onChange={(e) => setFilter(e.currentTarget.value)} />
      <span>{count} open</span>
      <ul className="loan-list">
        {shown.map((l) => (
          <li key={l.bookId} className={l.dueDay < today ? "late" : "loan"}>
            {l.member}
            <button type="button" onClick={() => onReturn(l.bookId)}>
              Return
            </button>
          </li>
        ))}
      </ul>
    </div>
  );
}
