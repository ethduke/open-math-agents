import ListFive
namespace Ryser13.Replay
open Orbit Check13 Lean Elab Command
def Before5 (n : Nat) := ∀ i, i < n → tf 5 ≤ item5 i
theorem seed5 : Before5 0 := by intro i h; omega
theorem more5 {n : Nat} (p : Before5 n) (q : tf 5 ≤ item5 n) : Before5 (n+1) := by
  intro i h
  by_cases e : i = n
  · subst i; exact q
  · exact p i (by omega)
elab "checkTransitionFive" : command => do
  let mut p := mkIdent `seed5
  for i in [0:1187] do
    let name := mkIdent (.mkSimple s!"step5_{i}")
    let target := mkIdent (.mkSimple s!"until5_{i+1}")
    let idx := Syntax.mkNumLit (toString (i+1))
    elabCommand (← `(theorem $target : Before5 $idx := more5 $p $name))
    p := target
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000
theorem finish5 (done : Before5 1187) :
    ((transitions 5).map (fun p => step cert 5 p.1 p.2)).min? = some (tf 5) := by
  rw [pairs5_eq,List.min?_eq_some_iff]
  constructor
  · exact List.mem_map.mpr ⟨([6,1,2,1,3],[2,1,0,1]),by decide +kernel,by decide +kernel⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    have len : pairs5.length = 1187 := by decide +kernel
    have q := done i (by omega)
    simpa only [item5,List.getElem?_eq_getElem hi,Option.getD_some,he] using q
end Ryser13.Replay
