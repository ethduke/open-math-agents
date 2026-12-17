import Transition3
namespace Ryser13.Replay
open Orbit Check13 Lean Elab Command

set_option maxRecDepth 36000
set_option maxHeartbeats 9000000
noncomputable def pairs6 := computedTransitions 6

-- Each test acts on a literal pair, with one shared check of the input list.
noncomputable def item6 (i : ℕ) :=
  let p := pairs6[i]?.getD ([],[])
  step cert 6 p.1 p.2
elab "transitionSix " a:num " through " b:num : command => do
  for i in [a.getNat:b.getNat+1] do
    let name := mkIdent (.mkSimple s!"step6_{i}")
    let idx := Syntax.mkNumLit (toString i)
    elabCommand (← `(theorem $name : tf 6 ≤ item6 $idx := by decide +kernel))
