import Blocks
namespace Ryser13.Replay
open Check13 Orbit Lean
elab "expectedFour" : term => return toExpr (level 4)
noncomputable def rows4 : List Masks := expectedFour
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def segment {α : Type} (xs : List α) (start count : ℕ) := (xs.drop start).take count
noncomputable def ok4 (i : ℕ) :=
  (segment rows4 (i*5) 5).all (fun r => decide (ff 4 ≤ shape cert 4 r))
elab "checkShape " a:num " to " b:num : command => do
  for i in [a.getNat:b.getNat+1] do
    let th := mkIdent (.mkSimple s!"bounds{i}")
    let j := Syntax.mkNumLit (toString i)
    Lean.Elab.Command.elabCommand (← `(theorem $th : ok4 $j = true := by decide +kernel))
end Ryser13.Replay
