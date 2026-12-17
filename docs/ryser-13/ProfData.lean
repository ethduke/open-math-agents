import FourthData
namespace Ryser13.Replay
open Orbit Check13 Lean
elab "profileRows" : term => return toExpr ((level 4).filter (·.contains 15))
noncomputable def prows : List Masks := profileRows
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem filtered : rows4.filter (·.contains 15) = prows := by decide +kernel
noncomputable def pro (n : ℕ) := profile cert prows[n]!
elab "checkProfiles " a:num " to " b:num : command => do
  for i in [a.getNat:b.getNat+1] do
    let th := mkIdent (.mkSimple s!"prof{i}")
    let j := Syntax.mkNumLit (toString i)
    Lean.Elab.Command.elabCommand (← `(theorem $th : (-138178 : Int) ≤ pro $j := by decide +kernel))
end Ryser13.Replay
