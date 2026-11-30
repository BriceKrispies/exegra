-- A Lean package outside formal/ for the lean-theorem claims that name a project's Lean package.
namespace LeanPkgFixture

def double (n : Nat) : Nat := n + n

theorem double_even (n : Nat) : double n % 2 = 0 := by
  unfold double; omega

theorem off_topic : 1 + 1 = 2 := rfl

end LeanPkgFixture
