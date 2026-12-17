import Extension
namespace Ryser13.Replay
open Finset Orbit Check13
variable {A : Mat} (ha : Lambda A 4)
noncomputable def bill (f : Sub → I → ℤ) (k : ℕ) :=
  ∑ S ∈ sets k, ∑ b ∈ univ \ S, f S b

include ha in
theorem shape_total (k : ℕ) (hk : k < 5) :
    fsum cert A (k+1) =
      (if k+1 < 5 then bill (extra A) (k+1) else 0) -
      (bill (charge A) k + if k = 0 then 0 else bill (extra A) k) := by
  have h : fsum cert A (k+1) = ∑ S ∈ sets (k+1),
      ((if k+1 < 5 then ∑ b ∈ univ \ S, extra A S b else 0) -
      ∑ b ∈ S, (charge A (S.erase b) b + if k = 0 then 0 else extra A (S.erase b) b)) := by
    apply sum_congr rfl
    intro S hS
    have hs := (in_sets _ _).mp hS
    have cov := matrix_coverage ha (nodup_toList S) (by rw [length_toList];omega)
    rw [length_toList] at cov
    obtain ⟨v⟩ := view_exists ha (by omega) (rep_spec cov).2
    have q := shape_eq ha v (by omega)
    rw [hs] at q
    simpa only [show k + 1 = 1 ↔ k = 0 by omega] using q
  rw [h,sum_sub_distrib]
  unfold bill
  rw [deletion k (charge A),deletion k (extra A)]
  split_ifs <;> simp only [sum_const_zero,sum_add_distrib,add_zero]

include ha in
theorem shape_cancel :
    (∑ j ∈ range 5, fsum cert A (j+1)) + ∑ j ∈ range 5, bill (charge A) j = 0 := by
  rw [sum_congr (s₂ := range 5) rfl (fun j hj => shape_total ha j (mem_range.mp hj))]
  simp only [sum_range_succ,sum_range_zero]
  norm_num
  simp only [if_pos (show 2 < 5 by decide),if_pos (show 3 < 5 by decide)]
  ring
end Ryser13.Replay
#print axioms Ryser13.Replay.shape_cancel
