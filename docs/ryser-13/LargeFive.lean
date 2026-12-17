import Transition3
namespace Ryser13.Replay
open Orbit Check13 Lean Elab Command

set_option maxRecDepth 35000
set_option maxHeartbeats 9000000
noncomputable def pairs5 := computedTransitions 5

-- Each test acts on a literal pair, with one shared check of the input list.
noncomputable def item5 (i : ℕ) :=
  let p := pairs5[i]?.getD ([],[])
  step cert 5 p.1 p.2
elab "transitionFive " a:num " through " b:num : command => do
  for i in [a.getNat:b.getNat+1] do
    let name := mkIdent (.mkSimple s!"step5_{i}")
    let idx := Syntax.mkNumLit (toString i)
    elabCommand (← `(theorem $name : tf 5 ≤ item5 $idx := by decide +kernel))
