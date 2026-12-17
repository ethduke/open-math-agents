import MarkSum
namespace Ryser13.Replay
open Orbit Check13 Finset

def markedSum (m : Weights) (A : Mat) :=
  ∑ s ∈ range 7, ∑ S ∈ sets s, ∑ b ∈ univ \ S, markedPart m s (H A (flags S)) (X A S b)

theorem swap_point (f : Sub → I → ℤ) :
    (∑ S ∈ chooseUpTo univ 6, ∑ b ∈ univ \ S, f S b) =
      ∑ b, ∑ S ∈ chooseUpTo (univ.erase b) 6, f S b := by
  have e (S : Sub) : univ \ S = univ.filter (fun b => b ∉ S) := by ext; simp
  simp_rw [e,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have eq : chooseUpTo (univ.erase b) 6 =
      (chooseUpTo univ 6).filter (fun S => b ∉ S) := by
    ext S
    simp [choose_mem,subset_erase,and_comm]
  rw [eq,sum_filter]

def paired (m : Weights) (A : Mat) (i b : I) (S T : Sub) :=
  (A i b : ℤ) * markWeight m S.card (∑ j ∈ S, A i j) T.card (∑ a ∈ T, A a b) (rectangle A S T)

theorem marked_total {A : Mat} (ha : Lambda A 4) (m : Weights) :
    markedSum m A = ∑ b, ∑ i, ∑ S ∈ chooseUpTo (univ.erase b) 6,
      ∑ T ∈ chooseUpTo (univ.erase i) 6, paired m A i b S T := by
  trans ∑ S ∈ chooseUpTo univ 6, ∑ b ∈ univ \ S, ∑ i, ∑ T ∈ chooseUpTo (univ.erase i) 6,
      paired m A i b S T
  · rw [← sumUpToSix,markedSum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun S hS => sum_congr rfl fun b hb => ?_
    rw [marked_expansion ha S b (mem_sdiff.mp hb).2,onNeighbors ha b]
    simp only [mul_sum,degree,sel,paired,(in_sets S s).mp hS]
  · rw [swap_point]
    exact sum_congr rfl fun b _ => sum_comm

theorem marked_cancel {A : Mat} (ha : Lambda A 4) (m : Weights) :
    markedSum m A + markedSum m A.transpose = 0 := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  rw [marked_total ha,marked_total ht,sum_comm,← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun b _ => ?_
  rw [sum_comm,← sum_add_distrib]
  refine sum_eq_zero fun T _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun S _ => ?_
  simp only [paired,markWeight,rect_swap A S T,Matrix.transpose_apply]
  ring

noncomputable def nearTerm (s : ℕ) (h x : Masks) :=
  -w cert "prof" (s::x) + (if s < 5 then w cert "shape" (s::(h++x)) else 0)
  - (if s == 3 then (x[3]! : ℤ)*w cert "starback" (h++x) else 0)

noncomputable def fullTerm (s : ℕ) (h : Masks) :=
  if s == 4 then (h[4]! : ℤ)*w cert "star" h else 0

noncomputable def neighborhoodNet (A : Mat) :=
  (∑ s ∈ range 7, ∑ S ∈ sets s, ((∑ b ∈ univ \ S, nearTerm s (H A (flags S)) (X A S b)) -
    fullTerm s (H A (flags S)))) +
    (∑ j ∈ range 5, fsum cert A (j+1)) + psum cert A

theorem separateRect (A : Mat) :
    rest A = rectSum cert A + markedSum cert A + neighborhoodNet A := by
  have eq (s : ℕ) (h x : Masks) : moving cert s h x = markedPart cert s h x + nearTerm s h x := by
    unfold moving nearTerm
    ring
  unfold rest localSum fixed rectSum markedSum neighborhoodNet fullTerm
  simp only [eq,sum_add_distrib,sum_sub_distrib]
  ring

theorem balance_of_neighborhood {A : Mat} (ha : Lambda A 4)
    (e : neighborhoodNet A + neighborhoodNet A.transpose = 0) : Balance cert A := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  apply balance_of_net ha
  rw [net_eq ha,net_eq ht,separateRect,separateRect]
  have h := marked_cancel ha cert
  have g := rect_cancel ha cert
  omega
end Ryser13.Replay
#print axioms Ryser13.Replay.balance_of_neighborhood
