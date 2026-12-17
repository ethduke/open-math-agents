import Pieces
namespace Ryser13.Replay
open Lean Elab Command
def Before (n : Nat) := ∀ i, i < n → tf 3 ≤ at3 i
theorem initial : Before 0 := by intro i h; omega
theorem more {n : Nat} (p : Before n) (q : tf 3 ≤ at3 n) : Before (n+1) := by
  intro i h
  by_cases e : i = n
  · exact e.symm ▸ q
  · exact p i (by omega)
elab "combineEntries " a:num " through " b:num : command => do
  let mut p := mkIdent (if a.getNat == 0 then `initial else .mkSimple s!"upto{a.getNat}")
  for i in [a.getNat:b.getNat+1] do
    let name := mkIdent (.mkSimple s!"entry{i}")
    let target := mkIdent (.mkSimple s!"upto{i+1}")
    let idx := Syntax.mkNumLit (toString (i+1))
    elabCommand (← `(theorem $target : Before $idx := more $p $name))
    p := target
