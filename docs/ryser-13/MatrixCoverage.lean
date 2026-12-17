import RyserProof
import Coverage

namespace Ryser13.Orbit
open Finset

def encode (A : Mat) : List I → I → Nat
  | [], _ => 0
  | j::l, i => encode A l i + A i j * 2^l.length

noncomputable def restriction (A : Mat) (l : List I) :=
  (univ : Finset I).toList.map (encode A l)

theorem pop_add {k x : Nat} (hk : k < 5) (hx : x < 2^k) :
    pop (x+2^k) = pop x + 1 := by
  have test : (List.range 5).all (fun j => (List.range (2^j)).all
      (fun a => pop (a + 2^j) == pop a + 1)) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp test k (List.mem_range.mpr hk))
    x (List.mem_range.mpr hx))

theorem encode_spec {A : Mat} (ha : Lambda A 4) (i : I) {l : List I} (h : l.length ≤ 5) :
    encode A l i < 2^l.length ∧ pop (encode A l i) = (l.map (A i)).sum := by
  induction l with
  | nil => simp only [encode,List.length_nil,List.map_nil,List.sum_nil]; decide +kernel
  | cons b l ih =>
    simp only [List.length_cons] at h
    obtain ⟨hx,hy⟩ := ih (by omega)
    simp only [encode,List.map_cons,List.sum_cons,List.length_cons,Nat.pow_succ]
    rcases ha.1 i b with e|e
    · simp [e,hy]; omega
    · simp only [e,one_mul,pop_add h hx]
      omega

theorem column {A : Mat} (ha : Lambda A 4) (b : I) {l : List I}
    (hl : l.Nodup) (hb : b ∉ l) (h : l.length < 5) (rows : List I) :
    rows.map (encode A (b::l)) ∈ grow (2^l.length) (rows.map (encode A l))
      (rows.map (fun i => A i b)).sum := by
  induction rows with
  | nil => simp [grow]
  | cons i rows ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases ha.1 i b with e|e
    · rw [show encode A (b::l) i = encode A l i by simp [encode,e],e,Nat.zero_add]
      exact skip ih
    · have room : pop (encode A l i) < 4 := by
        rw [(encode_spec ha i (by omega : l.length ≤ 5)).2]
        have le : ∑ j ∈ (b::l).toFinset, A i j ≤ ∑ j, A i j :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [ha.2.1 i,List.sum_toFinset _ (List.nodup_cons.mpr ⟨hb,hl⟩)] at le
        simp only [List.map_cons,List.sum_cons,e] at le
        change 1 + (l.map (A i)).sum ≤ 4 at le
        omega
      rw [show encode A (b::l) i = encode A l i + 2^l.length by simp [encode,e],e,Nat.add_comm 1]
      exact take room ih

theorem from_matrix {A : Mat} (ha : Lambda A 4) {l : List I}
    (hl : l.Nodup) (h : l.length ≤ 5) : Raw l.length (restriction A l) := by
  induction l with
  | nil =>
    simp [restriction,encode,List.map_const',I]
    exact Raw.empty
  | cons b l ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hl
    simp only [List.length_cons] at h ⊢
    apply Raw.add (ih ht (by omega))
    have g := column ha b ht hb h univ.toList
    rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,ha.2.2 b] at g
    exact g

theorem matrix_coverage {A : Mat} (ha : Lambda A 4) {l : List I}
    (hl : l.Nodup) (h : l.length ≤ 5) :
    ∃ r ∈ level l.length, Related l.length (restriction A l) r :=
  (coverage h (from_matrix ha hl h)).2
end Ryser13.Orbit
#print axioms Ryser13.Orbit.matrix_coverage
