import { useCallback, useState } from "react";

export function Counter({ start }: { start: number }) {
  const [n, setN] = useState(start);
  const bump = useCallback(() => setN((v) => v + 1), []);
  return (
    <button type="button" className="loan" onClick={bump}>
      {n}
    </button>
  );
}
