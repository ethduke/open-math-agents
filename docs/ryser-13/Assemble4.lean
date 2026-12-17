import ShapeBound
import ProfData
namespace Ryser13.Replay
open Orbit Check13 Lean Elab Command

def ProfileBefore (n : ℕ) := ∀ i, i < n → (-138178 : Int) ≤ pro i
theorem pStart : ProfileBefore 0 := by intro i h; omega
theorem pNext {n} (p : ProfileBefore n) (h : (-138178 : Int) ≤ pro n) :
    ProfileBefore (n+1) := by
  intro i hi
  by_cases e : i = n
  · subst i; exact h
  · exact p i (by omega)

-- Each generated proof consumes the preceding interval and one kernel inequality.
elab "joinChecks " kind:ident : command => do
  let shapeMode := kind.getId == `shapes
  let name := if shapeMode then "shapeUntil" else "profileUntil"
  let mut p := mkIdent (if shapeMode then `start else `pStart)
  for i in [0:(if shapeMode then 66 else 93)] do
    let src := mkIdent (.mkSimple ((if shapeMode then "bounds" else "prof") ++ toString i))
    let th := mkIdent (.mkSimple (name ++ toString (i+1)))
    let idx := Syntax.mkNumLit (toString (i+1))
    if shapeMode then
      elabCommand (← `(theorem $th : GoodBefore $idx := nextGood $p $src))
    else
      elabCommand (← `(theorem $th : ProfileBefore $idx := pNext $p $src))
    p := th

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
theorem profBound (done : ProfileBefore 93) :
    (prows.map (profile cert)).min? = some (-138178) := by
  rw [List.min?_eq_some_iff]
  constructor
  · exact List.mem_map.mpr ⟨[0,1,1,1,2,2,2,4,4,8,8,12,15],by decide +kernel,by decide +kernel⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    have len : prows.length = 93 := by decide +kernel
    have h := done i (by omega)
    simpa only [pro,getElem!_pos prows i hi] using h
end Ryser13.Replay
