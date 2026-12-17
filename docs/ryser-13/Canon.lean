import Drop
namespace Ryser13.Replay
open Finset Orbit Check13
variable {A : Mat} {S : Sub} {r s : Masks} (v : View A S r) (u : View A S s)
def ordered (x : Masks) := x.insertionSort (· ≤ ·)
theorem order_perm (p : r.Perm s) : ordered r = ordered s :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
    ((List.perm_insertionSort _ _).trans (p.trans (List.perm_insertionSort _ _).symm))

theorem align (hk : S.card ≤ 5) :
    ∃ p : Masks, p.Perm (List.range S.card) ∧ ∀ i, image p (v.code i) = u.code i := by
  let f := fun a => v.l.idxOf a
  let p := u.l.map f
  have ep : (v.l.map f) = List.range S.card := by
    apply List.ext_getElem (by simp [v.len])
    intro j h _
    simp only [List.length_map] at h
    rw [List.getElem_map,List.getElem_range]
    exact v.nd.idxOf_getElem j h
  have hp : p.Perm (List.range S.card) := ep ▸ (u.cols.trans v.cols.symm).map f
  refine ⟨p,hp,fun i => bits_ext hk (image_bits hk hp (v.bound i)).1 (u.bound i) ?_⟩
  intro j hj
  have h : j < u.l.length := by rw [u.len]; exact hj
  have b : v.l.idxOf u.l[j] < v.l.length :=
    List.idxOf_lt_length_iff.mpr ((u.cols.trans v.cols.symm).mem_iff.mp (List.getElem_mem h))
  rw [(image_bits hk hp (v.bound i)).2 j hj,v.spec i _ (perm_mem hp hj),u.spec i j hj,
    getElem!_pos p j (by simp [p,h]),getElem!_pos u.l j h]
  simp only [p,List.getElem_map,f,getElem!_pos v.l (v.l.idxOf u.l[j]) b,List.getElem_idxOf b]

def table (k : ℕ) (p : Masks) := ((List.range (2^k)).map (image p)).toArray
def lookup (t : Array ℕ) (x : ℕ) := t[x]?.getD 0
theorem read_table (p : Masks) (i : I) :
    lookup (table S.card p) (v.code i) = image p (v.code i) := by
  rw [lookup,table,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (v.bound i)]
  rfl

theorem transform_view {t : Array ℕ} (e : ∀ i, lookup t (v.code i) = u.code i) :
    transform t r = ordered s := by
  apply order_perm
  have q := v.rows.map (lookup t)
  simp only [List.map_map,Function.comp_def,e] at q
  exact q.trans u.rows.symm

theorem represent (hk : S.card ≤ 5) :
    ∃ t ∈ tables S.card, transform t r = ordered s ∧ ∀ i, lookup t (v.code i) = u.code i := by
  obtain ⟨p,hp,h⟩ := align v u hk
  have e (i) := (read_table v p i).trans (h i)
  exact ⟨table S.card p,List.mem_map.mpr ⟨p,List.mem_permutations'.mpr hp,rfl⟩,
    transform_view v u e,e⟩

include v in
theorem realize (hk : S.card ≤ 5) {t : Array ℕ} (ht : t ∈ tables S.card) :
    ∃ z : Masks, ∃ w : View A S z, transform t r = ordered z ∧ ∀ i, lookup t (v.code i) = w.code i := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  let w := v.relabel hk p (List.mem_permutations'.mp hp)
  exact ⟨_,w,transform_view v w (read_table v p),read_table v p⟩
