import Baseline

namespace Ryser13.Replay
open Finset Orbit Check13
variable {A : Mat} (ha : Lambda A 4) (S : Sub) (b : I) (hb : b ∉ S)

def X (A : Mat) (S : Sub) (b : I) := (List.range 4).map (incident A (flags S) b)
def enlarged (h x : Masks) := (h.zipWith (· - ·) (x ++ [0])).zipWith (· + ·) (0 :: x)

include ha hb in
theorem free (i : I) (hi : i ∈ neighbors A b) : degree A (flags S) i < 4 := by
  have h : ∑ j ∈ insert b S, A i j ≤ ∑ j, A i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hb,ha.2.1 i,(mem_filter.mp hi).2] at h
  rw [degree,sel]
  omega

include hb in
theorem inc_deg (i : I) :
    degree A (flags (insert b S)) i = A i b + degree A (flags S) i := by
  simp only [degree,sel,sum_insert hb]

include ha hb in
theorem shift (j : ℕ) :
    hist A (flags (insert b S)) j =
      hist A (flags S) j - incident A (flags S) b j +
      (if j = 0 then 0 else incident A (flags S) b (j-1)) := by
  let c := fun (s : Sub) (t : ℕ) => univ.filter (fun i => degree A (flags s) i = t)
  let l := c S j \ neighbors A b
  let r := if j = 0 then ∅ else (neighbors A b).filter (fun i => degree A (flags S) i = j-1)
  have split : c (insert b S) j = l ∪ r := by
    ext i
    by_cases h : j = 0 <;> rcases ha.1 i b with hi|hi <;>
      simp [c,l,r,h,neighbors,inc_deg S b hb,hi]; omega
  have dis : Disjoint l r := by
    rw [disjoint_left]
    intro i hi h
    have hn := (mem_sdiff.mp hi).2
    unfold r at h
    split at h
    · simp at h
    · exact hn (mem_filter.mp h).1
  have inter : c S j ∩ neighbors A b =
      (neighbors A b).filter (fun i => degree A (flags S) i = j) := by
    ext i
    simp [c,and_comm]
  change (c (insert b S) j).card = _
  rw [split,card_union_of_disjoint dis]
  have left : l.card = hist A (flags S) j - incident A (flags S) b j := by
    unfold l
    rw [card_sdiff,inter_comm,inter]
    rfl
  rw [left]
  unfold r
  split <;> rfl

include ha hb in
theorem enlarged_eq : enlarged (H A (flags S)) (X A S b) = H A (flags (insert b S)) := by
  have last : incident A (flags S) b 4 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have := free ha S b hb i hi
    omega
  have five : List.range 5 = [0,1,2,3,4] := rfl
  have four' : List.range 4 = [0,1,2,3] := rfl
  simp only [enlarged,H,X,five,four',List.map_cons,List.map_nil,shift ha S b hb,last]
  rfl

include ha hb in
theorem rev_eq :
    H A (flags (opposite S b)) = (H A (flags (insert b S))).reverse ∧
    X A (opposite S b) b = (X A S b).reverse := by
  have comp (i : I) :
      degree A (flags (opposite S b)) i + degree A (flags (insert b S)) i = 4 := by
    simp only [degree,sel,opposite]
    exact (sum_sdiff (subset_univ _) (f := fun j => A i j)).trans (ha.2.1 i)
  have h (j : ℕ) (hj : j ≤ 4) :
      hist A (flags (opposite S b)) j = hist A (flags (insert b S)) (4-j) := by
    unfold hist
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
    have := comp i
    omega
  have x (j : ℕ) (hj : j ≤ 3) :
      incident A (flags (opposite S b)) b j = incident A (flags S) b (3-j) := by
    unfold incident
    congr 1
    ext i
    simp only [mem_filter]
    exact and_congr_right fun hi => by
      have := comp i
      rw [inc_deg S b hb,(mem_filter.mp hi).2] at this
      omega
  have five : List.range 5 = [0,1,2,3,4] := rfl
  have four' : List.range 4 = [0,1,2,3] := rfl
  simp only [H,X,five,four',List.map_cons,List.map_nil,h 0 (by decide),h 1 (by decide),
    h 2 (by decide),h 3 (by decide),h 4 (by decide),x 0 (by decide),x 1 (by decide),
    x 2 (by decide),x 3 (by decide)]
  exact ⟨rfl,rfl⟩

def mirror (m : Weights) (h x : Masks) :=
  let hx := h ++ x
  let rev := (enlarged h x).reverse ++ x.reverse
  w m "sym" (rev ++ hx) - w m "sym" (hx ++ rev)

include ha in
theorem sym_zero (m : Weights) :
    (∑ S ∈ sets 6, ∑ b ∈ univ \ S, mirror m (H A (flags S)) (X A S b)) = 0 := by
  let f := fun S b => mirror m (H A (flags S)) (X A S b)
  have anti (S : Sub) (b : I) (hb : b ∉ S) : f (opposite S b) b = -f S b := by
    have e : opposite (opposite S b) b = S := by
      ext j
      by_cases h : j = b <;> simp [opposite,h,hb]
    have t (U : Sub) (hu : b ∉ U) : f U b =
        w m "sym" ((H A (flags (opposite U b)) ++ X A (opposite U b) b) ++
          (H A (flags U) ++ X A U b)) -
        w m "sym" ((H A (flags U) ++ X A U b) ++
          (H A (flags (opposite U b)) ++ X A (opposite U b) b)) := by
      obtain ⟨p,q⟩ := rev_eq ha U b hu
      unfold f mirror
      rw [p,q,enlarged_eq ha U b hu]
    rw [t _ (by simp [opposite]),e,t S hb,neg_sub]
  have h := middle f
  have c : (∑ S ∈ sets 6, ∑ b ∈ univ \ S, f (opposite S b) b) =
      -(∑ S ∈ sets 6, ∑ b ∈ univ \ S, f S b) := by
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun S _ => sum_congr rfl fun b h => anti S b (mem_sdiff.mp h).2
  have z := h.trans c
  change (∑ S ∈ sets 6, ∑ b ∈ univ \ S, f S b) = 0
  omega

theorem weighted_hist (s : I → Bool) (t : Sub) (k : ℕ) (f : ℕ → ℤ)
    (bound : ∀ i ∈ t, degree A s i < k) :
    (∑ j ∈ range k, (((t.filter fun i => degree A s i = j).card : ℤ) * f j)) =
    ∑ i ∈ t, f (degree A s i) := by
  have m (i : I) (hi : i ∈ t) : degree A s i ∈ range k := mem_range.mpr (bound i hi)
  rw [← sum_fiberwise_of_maps_to m]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_card_nsmul (b := f j),nsmul_eq_mul]
  intro i hi
  rw [(mem_filter.mp hi).2]

end Ryser13.Replay
#print axioms Ryser13.Replay.sym_zero
