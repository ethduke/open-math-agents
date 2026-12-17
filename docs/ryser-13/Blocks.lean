import LevelThree
namespace Ryser13.Replay
open Orbit Check13 Lean
def block (r : Masks) := (candidates 3 [r]).map (best (tables 4))
elab "rowfour " n:num : term => return toExpr (block rows3[n.getNat]!)
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
elab "verifyFourth " a:num " to " b:num : command => do
  for i in [a.getNat:b.getNat+1] do
    let nm := mkIdent (.mkSimple s!"data{i}")
    let th := mkIdent (.mkSimple s!"blockEq{i}")
    let j := Syntax.mkNumLit (toString i)
    Lean.Elab.Command.elabCommand (← `(noncomputable def $nm : List Masks := rowfour $j))
    Lean.Elab.Command.elabCommand (← `(theorem $th : block rows3[$j]! = $nm := by decide +kernel))
end Ryser13.Replay
