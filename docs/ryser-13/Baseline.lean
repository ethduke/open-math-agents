import CycleEquation
import Literal
namespace Ryser13.Replay
open Finset Orbit Check13
theorem by_size {A : Mat} (ha : Lambda A 4) :
    (∑ s ∈ range 7, ∑ S ∈ sets s, (2 : ℤ) * coeff A (flags S)) = (per A : ℤ) := by
  rw [← small_sum ha]
  have rank (f : I → Bool) (h : f ∈ univ.filter (fun f => (selected f).card ≤ 6)) :
      (selected f).card ∈ range 7 := mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [← sum_fiberwise_of_maps_to rank]
  apply sum_congr rfl
  intro s hs
  refine sum_bij' (fun S _ => flags S) (fun f _ => selected f) ?_ ?_ ?_ ?_ ?_
  · intro S h
    simp [sel,(in_sets S s).mp h,Nat.le_of_lt_succ (mem_range.mp hs)]
  · intro f h
    exact (in_sets _ _).mpr (mem_filter.mp h).2
  · intros; exact sel _
  · intro f _
    funext i
    simp [flags,selected]
  · intros; rfl

def leading (s : ℕ) (h : Masks) : ℤ :=
  2 * (-1 : ℤ)^s * (h.zipIdx.map fun (a,j) => (2-(j : ℤ))^a).prod

theorem leading_eq {A : Mat} (ha : Lambda A 4) {s : ℕ} {S : Sub} (hs : S ∈ sets s) :
    leading s (H A (flags S)) = (2 : ℤ) * coeff A (flags S) := by
  rw [hist_coeff ha,sel,(in_sets _ _).mp hs]
  have five : List.range 5 = [0,1,2,3,4] := rfl
  simp only [leading,H,five,List.map_cons,List.map_nil,List.zipIdx_cons,List.zipIdx_nil,
    List.prod_cons,List.prod_nil,prod_range_succ,prod_range_zero]
  ring

theorem normalization :
    (∑ s ∈ range 7, ∑ _S ∈ sets s, w cert "n" [s]) = base := by
  simp only [sum_const,nsmul_eq_mul,total]
  decide +kernel

theorem cycle_weight {A : Mat} (ha : Lambda A 4) :
    (∑ S ∈ sets 2, (((H A (flags S))[2]!.choose 2 : ℕ) : ℤ) * w cert "C" []) =
      slope * cycles A := by
  rw [← sum_mul,← Nat.cast_sum,constants.1,mul_comm]
  change slope * ((∑ S ∈ sets 2, (hist A (flags S) 2).choose 2 : ℕ) : ℤ) = _
  rw [cycle_equation ha]

-- Terms to cancel against transitions, profiles and the opposite orientation.
def potential (m : Weights) (s : ℕ) (h : Masks) : ℤ :=
  let key := s :: h
  let edgeSum := (h.zipIdx.map fun (a,j) =>
    (a : ℤ) * ((4-(j : ℤ))*w m "edge" (key ++ [j]) + j*w m "back" (key ++ [j]))).sum
  let rect := ((picks h 0 6).map fun (t,z,n) =>
    (n : ℤ)*(w m "rect" [t,s,z] - w m "rect" [s,t,z])).sum
  (13-(s : ℤ))*w m "out" key + s*w m "in" key + edgeSum + rect
    - (if s == 4 then (h[4]! : ℤ)*w m "star" h else 0)

noncomputable def net (A : Mat) :=
  (∑ s ∈ range 7, ((∑ S ∈ sets s, potential cert s (H A (flags S))) + tsum cert A s)) +
    (∑ j ∈ range 5, fsum cert A (j+1)) + psum cert A

theorem separate {A : Mat} (ha : Lambda A 4) {s : ℕ} {S : Sub} (hs : S ∈ sets s) :
    vertex cert s (H A (flags S)) =
      scale * ((2 : ℤ) * coeff A (flags S)) - w cert "n" [s] -
      (if s = 2 then (((H A (flags S))[2]!.choose 2 : ℕ) : ℤ)*w cert "C" [] else 0) +
      potential cert s (H A (flags S)) := by
  rw [← leading_eq ha hs]
  simp only [vertex,potential,leading,scale,beq_iff_eq]
  ring

theorem sum_cycles {A : Mat} (ha : Lambda A 4) :
    (∑ s ∈ range 7, ∑ S ∈ sets s, if s = 2 then
      (((H A (flags S))[2]!.choose 2 : ℕ) : ℤ)*w cert "C" [] else 0) = slope * cycles A := by
  rw [sum_eq_single 2]
  · simpa using cycle_weight ha
  · intro s _ hn
    simp [hn]
  · simp

theorem decomposition {A : Mat} (ha : Lambda A 4) :
    score cert A = scale * (per A : ℤ) - base - slope * cycles A + net A := by
  have n (s : ℕ) : nsum cert A s =
      scale * (∑ S ∈ sets s, (2 : ℤ) * coeff A (flags S)) - (∑ _S ∈ sets s, w cert "n" [s]) -
      (∑ S ∈ sets s, if s = 2 then
        (((H A (flags S))[2]!.choose 2 : ℕ) : ℤ)*w cert "C" [] else 0) +
      (∑ S ∈ sets s, potential cert s (H A (flags S))) := by
    rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ hs => separate ha hs
  unfold score net
  simp only [n,sum_add_distrib,sum_sub_distrib,normalization,sum_cycles ha]
  rw [← mul_sum,by_size ha]
  ring

theorem cycles_transpose {A : Mat} (ha : Lambda A 4) : cycles A.transpose = cycles A := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  rw [cycle_pairs ht,Matrix.transpose_transpose,← cycle_equation ha]
  apply sum_congr rfl
  intro S hs
  rw [hist_two ha hs]

theorem balance_of_net {A : Mat} (ha : Lambda A 4) (h : net A + net A.transpose = 0) :
    Balance cert A := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  unfold Balance
  rw [decomposition ha,decomposition ht,per_transpose,cycles_transpose ha]
  omega

end Ryser13.Replay
#print axioms Ryser13.Replay.balance_of_net
