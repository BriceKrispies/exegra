-- A module the root module LeanPkgFixture does not import: reachable only when the package lists it.
import LeanPkgFixture.Basic

namespace LeanPkgFixture

theorem double_add (m n : Nat) : double (m + n) = double m + double n := by
  unfold double; omega

end LeanPkgFixture
