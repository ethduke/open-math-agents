import List4
namespace Ryser13.Replay
open Orbit Check13 Lean Elab Command
def Before4 (n : Nat) := ∀ i, i < n → tf 4 ≤ item4 i
theorem seed4 : Before4 0 := by intro i h; omega
theorem more4 {n : Nat} (p : Before4 n) (q : tf 4 ≤ item4 n) : Before4 (n+1) := by
  intro i h
  by_cases e : i = n
  · subst i; exact q
  · exact p i (by omega)
elab "checkTransitionList" : command => do
  let mut p := mkIdent `seed4
  for i in [0:771] do
    let name := mkIdent (.mkSimple s!"step4_{i}")
    let target := mkIdent (.mkSimple s!"until4_{i+1}")
    let idx := Syntax.mkNumLit (toString (i+1))
    elabCommand (← `(theorem $target : Before4 $idx := more4 $p $name))
    p := target
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000
theorem finish4 (done : Before4 771) :
    ((transitions 4).map (fun p => step cert 4 p.1 p.2)).min? = some (tf 4) := by
  rw [pairs4_eq,List.min?_eq_some_iff]
  constructor
  · exact List.mem_map.mpr ⟨([8,0,1,2,2],[2,0,0,2]),by decide +kernel,by decide +kernel⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    have len : pairs4.length = 771 := by decide +kernel
    have q := done i (by omega)
    simpa only [item4,List.getElem?_eq_getElem hi,Option.getD_some,he] using q
end Ryser13.Replay
