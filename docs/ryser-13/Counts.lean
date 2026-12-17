import MatrixCoverage
namespace Ryser13.Orbit
open Finset

theorem vectors_cons {a x n : ℕ} {r s : Masks} :
    x :: s ∈ vectors (a::r) n ↔ x ≤ a ∧ x ≤ n ∧ s ∈ vectors r (n-x) := by
  simp [vectors, and_assoc, Nat.lt_succ_iff]

variable {A : Mat} (ha : Lambda A 4) (s : I → Bool)
def H (A : Mat) (s : I → Bool) := (List.range 5).map (hist A s)

include ha in
theorem deg_le (i : I) : degree A s i ≤ 4 ∧ degree A s i ≤ (selected s).card := by
  constructor
  · rw [← ha.2.1 i]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  · have q : degree A s i ≤ ∑ _j ∈ selected s, (1 : ℕ) := by
      apply sum_le_sum
      intro j _
      rcases ha.1 i j with h|h <;> omega
    simpa using q

include ha in
theorem weight_sum (f : ℕ → ℕ) :
    ∑ j ∈ range 5, hist A s j * f j = ∑ i, f (degree A s i) := by
  have m (i : I) (_ : i ∈ univ) : degree A s i ∈ range 5 :=
    mem_range.mpr (Nat.lt_succ_of_le (deg_le ha s i).1)
  rw [← sum_fiberwise_of_maps_to m]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_card_nsmul (b := f j),smul_eq_mul]
  · rfl
  · intro i hi
    rw [(mem_filter.mp hi).2]

include ha in
theorem hist_coverage : H A s ∈ histograms (selected s).card := by
  let h := hist A s
  let n := (selected s).card
  have caps (j : ℕ) : h j ≤ if j ≤ n then 13 else 0 := by
    split
    · exact le_trans (card_le_univ _) (by simp [I])
    · have e : (univ.filter fun i => degree A s i = j) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have := (deg_le ha s i).2
        have := (mem_filter.mp hi).2
        unfold n at *
        omega
      simp [h,hist,e]
  have mass := weight_sum ha s (fun _ => 1)
  have wt := weight_sum ha s id
  simp only [id_eq,degree] at wt
  replace wt := wt.trans (sum_comm (f := fun i j => A i j))
  simp only [ha.2.2,sum_const,smul_eq_mul] at wt
  simp [sum_range_succ,I] at mass
  simp only [sum_range_succ,sum_range_zero,zero_add] at wt
  have e5 : List.range 5 = [0,1,2,3,4] := rfl
  simp only [histograms,H,e5,List.map_cons,List.map_nil,List.mem_filter,
    vectors_cons,List.zipIdx_cons,List.zipIdx_nil,List.sum_cons,List.sum_nil,
    beq_iff_eq]
  refine ⟨?_,?_⟩
  · have last (t : ℕ) : ([] : Masks) ∈ vectors [] t ↔ t = 0 := by simp [vectors]
    rw [last]
    refine ⟨caps 0,?_,caps 1,?_,caps 2,?_,caps 3,?_,caps 4,?_,?_⟩ <;> omega
  · omega

def neighbors (A : Mat) (b : I) := univ.filter fun i => A i b = 1

include ha in
theorem four (b : I) : (neighbors A b).card = 4 := by
  rw [← ha.2.2 b]
  unfold neighbors
  exact (sum_boole (R := ℕ) (fun i => A i b = 1) univ).symm.trans (by
    apply sum_congr rfl
    intro i _
    rcases ha.1 i b with e|e <;> simp [e])

def incident (A : Mat) (s : I → Bool) (b : I) (j : ℕ) :=
  ((neighbors A b).filter fun i => degree A s i = j).card

include ha in
theorem transition_coverage (b : I) (hb : b ∉ selected s) :
    (H A s, (List.range 4).map (incident A s b)) ∈ transitions (selected s).card := by
  have le (i : I) (hi : i ∈ neighbors A b) : degree A s i ∈ range 4 := by
    have h : ∑ j ∈ insert b (selected s), A i j ≤ ∑ j, A i j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hb,ha.2.1 i,(mem_filter.mp hi).2] at h
    unfold degree
    rw [mem_range]
    omega
  have mass := sum_fiberwise_of_maps_to le (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,four ha b,sum_range_succ,sum_range_zero] at mass
  have caps (j : ℕ) : incident A s b j ≤ hist A s j :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  refine List.mem_flatMap.mpr ⟨_,hist_coverage ha s,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  change [incident A s b 0,incident A s b 1,incident A s b 2,incident A s b 3] ∈
    vectors [hist A s 0,hist A s 1,hist A s 2,hist A s 3] 4
  have last (t : ℕ) : ([] : Masks) ∈ vectors [] t ↔ t = 0 := by simp [vectors]
  simp only [vectors_cons,last]
  refine ⟨caps 0,?_,caps 1,?_,caps 2,?_,caps 3,?_,?_⟩ <;> unfold incident <;> omega

theorem full_mask {r t : Masks} (h : Related 4 r t) (hr : 15 ∈ r) : 15 ∈ t := by
  induction h with
  | rows e => exact e.mem_iff.mp hr
  | trans _ _ ih jh => exact jh (ih hr)
  | cols r p hp =>
    have all : (List.range 4).permutations'.all (fun q => image q 15 == 15) = true :=
      by decide +kernel
    exact List.mem_map.mpr ⟨15,hr,eq_of_beq
      (List.all_eq_true.mp all p (List.mem_permutations'.mpr hp))⟩

include ha in
theorem profile_coverage (b : I) :
    ∃ r ∈ (level 4).filter (·.contains 15),
      Related 4 (restriction A.transpose (neighbors A b).toList) r := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  let l := (neighbors A b).toList
  have len : l.length = 4 := by simp [l,four ha b]
  obtain ⟨r,hr,e⟩ := matrix_coverage ht (l := l) (nodup_toList _) (by omega)
  rw [len] at hr e
  refine ⟨r,List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr (full_mask e ?_)⟩,e⟩
  refine List.mem_map.mpr ⟨b,by simp,?_⟩
  have aux (t : List I) (h : ∀ i ∈ t, A i b = 1) :
      encode A.transpose t b + 1 = 2^t.length := by
    induction t with
    | nil => rfl
    | cons i t ih =>
      have := ih (fun j hj => h j (by simp [hj]))
      rw [encode,Matrix.transpose_apply,h i (by simp),one_mul,List.length_cons,Nat.pow_succ]
      omega
  have h := aux l (fun j hj => (mem_filter.mp (mem_toList.mp hj)).2)
  rw [len] at h
  change encode A.transpose l b = 15
  omega

end Ryser13.Orbit
#print axioms Ryser13.Orbit.hist_coverage
#print axioms Ryser13.Orbit.transition_coverage
#print axioms Ryser13.Orbit.profile_coverage
