import Transition3
namespace Ryser13.Replay
open Lean Elab Command
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
-- Give each expensive reduction its own kernel declaration.
elab "checkBlock " a:num " through " b:num : command => do
  for i in [a.getNat:b.getNat+1] do
    let name := mkIdent (.mkSimple s!"entry{i}")
    let idx := Syntax.mkNumLit (toString i)
    elabCommand (← `(theorem $name : tf 3 ≤ at3 $idx := by decide +kernel))
