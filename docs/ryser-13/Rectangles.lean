import Selections
namespace Ryser13.Replay
open Orbit Check13 Finset
def delta (m : Weights) (s t z : ℕ) :=
  w m "rect" [t,s,z] - w m "rect" [s,t,z]

theorem rect_part {A : Mat} (ha : Lambda A 4) (m : Weights) (s : ℕ) (S : Sub) :
    rectPart m s (H A (flags S)) =
      ∑ T ∈ chooseUpTo univ 6, delta m s T.card (rectangle A S T) := by
  have e : H A (flags S) = distribution (degree A (flags S)) univ 0 5 := by
    simp [H,distribution,hist,bins]
  rw [e]
  refine (tally_eq (degree A (flags S)) univ 0 5 6 (delta m s)
    (fun i _ => ⟨Nat.zero_le _, Nat.lt_succ_of_le (deg_le ha _ i).1⟩)).trans ?_
  simp only [degree,sel,rectangle]

def rectSum (m : Weights) (A : Mat) :=
  ∑ s ∈ range 7, ∑ S ∈ sets s, rectPart m s (H A (flags S))

theorem sumUpToSix (f : Sub → ℤ) :
    (∑ s ∈ range 7, ∑ S ∈ sets s, f S) = ∑ S ∈ chooseUpTo univ 6, f S := by
  rw [byCard]
  rfl

theorem rect_expand {A : Mat} (ha : Lambda A 4) (m : Weights) :
    rectSum m A =
    ∑ S ∈ chooseUpTo univ 6, ∑ T ∈ chooseUpTo univ 6,
      delta m S.card T.card (rectangle A S T) := by
  rw [← sumUpToSix]
  unfold rectSum
  refine sum_congr rfl fun s _ => sum_congr rfl fun S hS => ?_
  rw [(in_sets S s).mp hS,rect_part ha]

theorem rect_cancel {A : Mat} (ha : Lambda A 4) (m : Weights) :
    rectSum m A + rectSum m A.transpose = 0 := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  rw [rect_expand ha,rect_expand ht,sum_comm,← sum_add_distrib]
  refine sum_eq_zero fun T _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun S _ => ?_
  rw [rect_swap A S T]
  unfold delta
  omega
end Ryser13.Replay
#print axioms Ryser13.Replay.rect_cancel
