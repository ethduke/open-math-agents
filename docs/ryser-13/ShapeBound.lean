import FourthData
namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem inside {α : Type} (xs : List α) (i : ℕ) (hi : i < xs.length) :
    xs[i] ∈ segment xs (i/5 * 5) 5 := by
  have h : i%5 < (segment xs (i/5 * 5) 5).length := by
    simp only [segment,List.length_take,List.length_drop]
    omega
  unfold segment at h ⊢
  have e := List.getElem_mem h
  rw [List.getElem_take,List.getElem_drop] at e
  simpa only [show i/5*5 + i%5 = i by omega] using e

def GoodBefore (n : ℕ) := ∀ i, i < n → ok4 i = true
theorem start : GoodBefore 0 := by intro i h; omega
theorem nextGood {n} (p : GoodBefore n) (h : ok4 n = true) : GoodBefore (n+1) := by
  intro i hi
  by_cases e : i = n
  · subst i; exact h
  · exact p i (by omega)

theorem boundFourth (done : GoodBefore 66) :
    (rows4.map (shape cert 4)).min? = some (ff 4) := by
  rw [List.min?_eq_some_iff]
  constructor
  · exact List.mem_map.mpr ⟨[0,0,0,0,0,0,3,3,5,10,12,13,14],by decide +kernel,by decide +kernel⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have len : rows4.length = 326 := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp (done (i/5) (by omega)) _ (inside rows4 i hi))
end Ryser13.Replay
