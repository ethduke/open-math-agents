import Stars
namespace Ryser13.Replay
open Finset Orbit Check13
variable {A : Mat}

theorem near_sums (A : Mat) (s : ℕ) :
    (∑ S ∈ sets s, ((∑ b ∈ univ \ S, nearTerm s (H A (flags S)) (X A S b)) -
      fullTerm s (H A (flags S)))) =
    -bill (profCost A) s + (if s < 5 then bill (charge A) s else 0) -
      (if s = 3 then bill (retro A) s else 0) -
      (if s = 4 then ∑ S ∈ sets s, directStar A S else 0) := by
  have e (S : Sub) (hs : S ∈ sets s) (b : I) :
      nearTerm s (H A (flags S)) (X A S b) =
      -profCost A S b + (if s < 5 then charge A S b else 0) -
        (if s = 3 then retro A S b else 0) := by
    simp only [profCost,charge,retro,nearTerm,beq_iff_eq,(in_sets _ _).mp hs]
  rw [sum_congr rfl (fun S hs => congrArg (· - fullTerm s (H A (flags S)))
    (sum_congr rfl (fun b _ => e S hs b)))]
  simp only [fullTerm,beq_iff_eq,bill,directStar,star]
  split_ifs <;> simp only [sum_sub_distrib,sum_add_distrib,sum_neg_distrib,sum_const_zero]

theorem neighborhood_eq (ha : Lambda A 4) :
    neighborhoodNet A = rewards A.transpose - rewards A := by
  unfold neighborhoodNet
  simp_rw [near_sums]
  have h : (range 7).filter (fun s => s < 5) = range 5 := by ext; simp; omega
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_neg_distrib,← sum_filter,h,
    sum_ite_eq',sum_ite_eq',if_pos (show 3 ∈ range 7 by decide),
    if_pos (show 4 ∈ range 7 by decide),profile_total ha]
  have a := star_total ha
  have b := shape_cancel ha
  omega

theorem cancellation (A : Mat) (ha : Lambda A 4) : Balance cert A := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  apply balance_of_neighborhood ha
  rw [neighborhood_eq ha,neighborhood_eq ht,Matrix.transpose_transpose]
  ring
end Ryser13.Replay
#print axioms Ryser13.Replay.cancellation
