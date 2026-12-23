import Fixtures.Derivation
namespace DerProbe
open Kernel.Der
def divisor : Problem :=
  { facts := [([], .ne (v 0)), ([], .le (0 - v 0))], reads := [⟨0, 0, []⟩], ranges := [(0, 0, u64), (1, 0, u64)],
    goal := .rel (.ne (v 0)), next := 2 }
#guard deriveCanon divisor == .proved
theorem p1 : deriveCanon twoX = .proved := by decide +kernel
theorem p2 : deriveCanon divisor = .proved := by decide +kernel
theorem p3 : deriveCanon fn8 = .proved := by decide +kernel
theorem p4 : theory TheoryChoice.first [] chainEqs = true := by decide +kernel
theorem p5 : deriveCanon { divisor with facts := [] } ≠ .proved := by decide +kernel
#print axioms p2
end DerProbe
