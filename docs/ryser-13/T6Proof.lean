import ListSix
namespace Ryser13.Replay
open Orbit Check13 Lean Elab Command
def Before6 (n : Nat) := ∀ i, i < n → tf 6 ≤ item6 i
theorem seed6 : Before6 0 := by intro i h; omega
theorem more6 {n : Nat} (p : Before6 n) (q : tf 6 ≤ item6 n) : Before6 (n+1) := by
  intro i h
  by_cases e : i = n
  · subst i; exact q
  · exact p i (by omega)
elab "checkTransitionSix" : command => do
  let mut p := mkIdent `seed6
  for i in [0:1367] do
    let name := mkIdent (.mkSimple s!"step6_{i}")
    let target := mkIdent (.mkSimple s!"until6_{i+1}")
    let idx := Syntax.mkNumLit (toString (i+1))
    elabCommand (← `(theorem $target : Before6 $idx := more6 $p $name))
    p := target
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000
theorem finish6 (done : Before6 1367) :
    ((transitions 6).map (fun p => step cert 6 p.1 p.2)).min? = some (tf 6) := by
  rw [pairs6_eq,List.min?_eq_some_iff]
  constructor
  · exact List.mem_map.mpr ⟨([3,2,4,2,2],[0,1,1,2]),by decide +kernel,by decide +kernel⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    have len : pairs6.length = 1367 := by decide +kernel
    have q := done i (by omega)
    simpa only [item6,List.getElem?_eq_getElem hi,Option.getD_some,he] using q
end Ryser13.Replay
