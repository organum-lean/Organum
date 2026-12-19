import Organum.Core

namespace Organum

/-- Toy: three pass/fail verdicts, entered by hand as a test fixture. -/
def R : Block where
  id      := "toy-verdicts"
  frame   := { name := "toy", query := "none", asOf := "2026-12-19" }
  unit    := "verdict"
  gen     := .unknown
  sel     := .convenience
  incl    := .unknown
  warrant := .asserted
  tier    := .structured
  intake  := { source := "none", entered := "TODAY", route := "manual", submitter := "AUTHOR" }
  obs     := [⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩]

end Organum
