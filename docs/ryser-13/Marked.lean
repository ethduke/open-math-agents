import Rectangles
namespace Ryser13.Replay
open Orbit Check13 Finset
variable {A : Mat} (ha : Lambda A 4) (S : Sub) (b : I) (hb : b ∉ S)

def outside (h x : Masks) := h.zipWith (· - ·) (x ++ [0])
def removeOne (x : Masks) (j : ℕ) := x.set j (x[j]! - 1)

include ha hb in
theorem outer_hist :
    outside (H A (flags S)) (X A S b) =
      distribution (degree A (flags S)) (univ \ neighbors A b) 0 5 := by
  let d := degree A (flags S)
  have eq (j : ℕ) :
      bins d (univ \ neighbors A b) j = hist A (flags S) j - incident A (flags S) b j := by
    have e : ((univ \ neighbors A b).filter fun i => d i = j) =
        (univ.filter fun i => d i = j) \ neighbors A b := by
      ext i
      simp [and_comm]
    have g : neighbors A b ∩ (univ.filter fun i => d i = j) =
        ((neighbors A b).filter fun i => d i = j) := by
      ext i
      simp
    unfold bins
    rw [e,card_sdiff,g]
    rfl
  have e4 : incident A (flags S) b 4 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have := free ha S b hb i hi
    omega
  have five : List.range 5 = [0,1,2,3,4] := rfl
  have four' : List.range 4 = [0,1,2,3] := rfl
  change _ = distribution d _ _ _
  simp only [distribution,Nat.zero_add,five,four',outside,H,X,List.map_cons,List.map_nil,eq,e4]
  rfl

theorem inner_hist {i : I} (hi : i ∈ neighbors A b) :
    removeOne (X A S b) (degree A (flags S) i) =
      distribution (degree A (flags S)) ((neighbors A b).erase i) 0 4 := by
  let d := degree A (flags S)
  change removeOne _ (d i) = distribution d _ _ _
  unfold removeOne
  apply List.ext_getElem
  · simp [distribution,X]
  intro j h g
  rw [List.getElem_set]
  unfold distribution at g ⊢
  rw [List.getElem_map,List.getElem_range,Nat.zero_add,bins,filter_erase]
  split
  · next e =>
      subst j
      rw [card_erase_of_mem (s := (neighbors A b).filter (fun x => d x = d i)) (mem_filter.mpr ⟨hi,rfl⟩)]
      have lt : d i < (X A S b).length := by simpa using h
      rw [getElem!_pos (X A S b) (d i) lt]
      unfold X at *
      rw [List.getElem_map,List.getElem_range]
      rfl
  · next e =>
      rw [erase_eq_of_notMem (by simp [e])]
      unfold X at *
      rw [List.getElem_map,List.getElem_range]
      rfl

def markWeight (m : Weights) (s j t q z : ℕ) :=
  w m "mark" [t,q,s,j,1,z] - w m "mark" [s,j,t,q,1,z]

def inner (m : Weights) (s j : ℕ) (r o : Masks) :=
  tally r 0 3 (fun q u => tally o 0 6 (fun b v =>
    if q+b > 6 then 0 else markWeight m s j (q+b) q (u+v)))

theorem marked_dot (m : Weights) (s : ℕ) (h x : Masks) :
    markedPart m s h x =
    dot x (fun j => inner m s j (removeOne x j) (outside h x)) := by
  unfold markedPart dot
  dsimp only
  congr 1
  apply List.map_congr_left
  rintro ⟨a,j⟩ h
  obtain ⟨_,lt,e⟩ := List.mem_zipIdx h
  simp only [Nat.zero_add,Nat.sub_zero] at lt e
  have he : x[j]! = a := (getElem!_pos x j lt).trans e.symm
  by_cases ha : a = 0
  · simp [ha]
  · simp only [beq_iff_eq,ha,if_false,inner,removeOne,he,tally,markWeight,outside]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨q,u,y⟩ _
    dsimp only
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨b,v,z⟩ _
    dsimp only
    split <;> simp
