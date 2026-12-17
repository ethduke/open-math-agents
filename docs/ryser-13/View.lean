import Bits
import Bits2

namespace Ryser13.Replay
open Orbit Check13 Finset

theorem image_bits {p : Masks} {x k : ℕ} (hk : k ≤ 5) (hp : p.Perm (List.range k)) (hx : x < 2^k) :
    image p x < 2^k ∧ ∀ j < k, bit (image p x) j = bit x p[j]! := by
  have t := images
  simp only [List.all_eq_true,List.mem_range,imageTest,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
  exact t k (by omega) p (List.mem_permutations'.mpr hp) x hx

structure View (A : Mat) (S : Sub) (r : Masks) where
  l : List I
  code : I → ℕ
  cols : l.Perm S.toList
  rows : r.Perm (univ.toList.map code)
  bound : ∀ i, code i < 2^S.card
  spec : ∀ i j, j < S.card → bit (code i) j = A i l[j]!

variable {A : Mat} {S : Sub} {r t : Masks}

theorem mapIndex {α : Type} [Inhabited α] (l : List α) {k} (hk : l.length = k) :
    (List.range k).map (fun j => l[j]!) = l := by
  subst k
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map,List.getElem_range,getElem!_pos l i hi]

theorem perm_mem {p : Masks} {k j : ℕ} (hp : p.Perm (List.range k)) (hj : j < k) :
    p[j]! < k := by
  have h : j < p.length := by rw [hp.length_eq,List.length_range]; exact hj
  rw [getElem!_pos p j h]
  exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem h))

theorem View.len (v : View A S r) : v.l.length = S.card :=
  v.cols.length_eq.trans (length_toList _)

def View.relabel (v : View A S r) (hk : S.card ≤ 5) (p : Masks) (hp : p.Perm (List.range S.card)) :
    View A S (r.map (image p)) where
  l := p.map (fun j => v.l[j]!)
  code := fun i => image p (v.code i)
  cols := by
    have h := hp.map (fun j => v.l[j]!)
    rw [mapIndex _ v.len] at h
    exact h.trans v.cols
  rows := by simpa only [List.map_map,Function.comp_def] using v.rows.map (image p)
  bound i := (image_bits hk hp (v.bound i)).1
  spec i j hj := by
    have h : j < p.length := by rw [hp.length_eq,List.length_range]; exact hj
    rw [(image_bits hk hp (v.bound i)).2 j hj,v.spec i _ (perm_mem hp hj),
      getElem!_pos (p.map (fun i => v.l[i]!)) j (by simp [h]),List.getElem_map,getElem!_pos p j h]

theorem encode_view (ha : Lambda A 4) {l : List I} (h : l.length ≤ 5) (i : I) :
    ∀ j < l.length, bit (encode A l i) j = A i l.reverse[j]! := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons] at h
    intro j hj
    rw [List.length_cons] at hj
    have e := bit_push (k := l.length) (x := encode A l i) (z := A i b)
      (by omega) (encode_spec ha i (by omega : l.length ≤ 5)).1 (by rcases ha.1 i b with t|t <;> omega)
    rw [encode,List.reverse_cons,getElem!_pos _ _ (by simp; omega)]
    by_cases q : j = l.length
    · subst j; rw [e.1,List.getElem_append_right (by simp)]; simp
    · have a : j < l.reverse.length := by simp; omega
      rw [e.2 j (by omega),List.getElem_append_left a,ih (by omega) j (by omega),getElem!_pos l.reverse j a]

noncomputable def rawView (ha : Lambda A 4) (S : Sub) (hk : S.card ≤ 5) :
    View A S (restriction A S.toList) where
  l := S.toList.reverse
  code := encode A S.toList
  cols := List.reverse_perm _
  rows := .refl _
  bound i := by simpa using (encode_spec ha i (show S.toList.length ≤ 5 by simpa)).1
  spec i j hj := encode_view ha (by simpa) i j (by simpa)

theorem view_exists (ha : Lambda A 4) (hk : S.card ≤ 5)
    (h : Related S.card (restriction A S.toList) r) : Nonempty (View A S r) := by
  suffices ∀ u v, Related S.card u v → View A S u → Nonempty (View A S v) from
    this _ _ h (rawView ha S hk)
  intro u v e
  induction e with
  | rows p => exact fun w => ⟨{w with rows := p.symm.trans w.rows}⟩
  | cols _ p hp => exact fun w => ⟨w.relabel hk p hp⟩
  | trans _ _ ih jh =>
    intro w
    obtain ⟨x⟩ := ih w
    exact jh x
