import View
import Shift
namespace Ryser13.Replay
open Finset Orbit Check13
variable {A : Mat} {S : Sub} {r : Masks} (v : View A S r)

theorem View.nd : v.l.Nodup := v.cols.symm.nodup (nodup_toList _)

theorem View.at_mem {j : ℕ} (hj : j < S.card) : v.l[j]! ∈ S := by
  rw [getElem!_pos _ _ (by rw [v.len]; exact hj)]
  exact mem_toList.mp (v.cols.mem_iff.mp (List.getElem_mem _))

def View.drop (hk : S.card ≤ 5) {j : ℕ} (hj : j < S.card) :
    View A (S.erase v.l[j]!) (del r j).1 where
  l := v.l.eraseIdx j
  code i := smaller (v.code i) j
  cols := by
    have h : j < v.l.length := v.len.symm ▸ hj
    rw [← v.nd.erase_getElem j h,getElem!_pos v.l j h]
    apply (List.perm_ext_iff_of_nodup (v.nd.erase _) (nodup_toList _)).mpr
    intro b
    rw [v.nd.mem_erase_iff,v.cols.mem_iff,mem_toList,mem_toList,mem_erase]
  rows := by simpa only [del,List.map_map,Function.comp_def] using v.rows.map (fun x => smaller x j)
  bound i := by
    rw [card_erase_of_mem (v.at_mem hj)]
    exact (bit_drop hk (v.bound i) hj).1
  spec i t ht := by
    rw [card_erase_of_mem (v.at_mem hj)] at ht
    have h : t < (v.l.eraseIdx j).length := by rw [List.length_eraseIdx_of_lt (by rw [v.len]; exact hj),v.len]; exact ht
    rw [(bit_drop hk (v.bound i) hj).2 t ht,getElem!_pos (v.l.eraseIdx j) t h,List.getElem_eraseIdx]
    split <;> simp only [*, v.spec i _ (show t < S.card by omega),
      v.spec i _ (show t+1 < S.card by omega),getElem!_pos v.l t (by rw [v.len]; omega),
      getElem!_pos v.l (t+1) (by rw [v.len]; omega)]

theorem View.pop_degree (hk : S.card ≤ 5) (i : I) :
    pop (v.code i) = degree A (flags S) i := by
  rw [pop_eq hk (v.bound i),degree,sel]
  have h := List.sum_toFinset (A i) (nodup_toList S)
  rw [toList_toFinset] at h
  rw [h,← (v.cols.map (A i)).sum_eq]
  have e := congrArg (List.map (A i)) (mapIndex v.l v.len)
  rw [List.map_map] at e
  rw [← e]
  exact congrArg List.sum (List.map_congr_left fun j hj => v.spec i j (List.mem_range.mp hj))

theorem hist_perm {u : Masks} {f : I → ℕ} {U : Sub}
    (p : u.Perm (U.toList.map f)) (n : ℕ) :
    histo n u = (List.range n).map (fun j => (U.filter fun i => f i = j).card) := by
  apply List.map_congr_left
  intro j _
  rw [p.count_eq,List.count_eq_length_filter,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup ((nodup_toList U).filter _),List.toFinset_filter]
  simp

include v in
theorem View.histo_eq (hk : S.card ≤ 5) :
    histo 5 (r.map pop) = H A (flags S) := by
  have p := v.rows.map pop
  simp only [List.map_map,Function.comp_def,v.pop_degree hk] at p
  exact hist_perm p 5

theorem View.markedRows (hk : S.card ≤ 5) {j : ℕ} (hj : j < S.card) :
    (del r j).2.1.Perm ((neighbors A v.l[j]!).toList.map (v.drop hk hj).code) := by
  have p := v.rows.filter (fun x => bit x j == 1)
  rw [List.filter_map] at p
  have q : ((univ : Sub).toList.filter ((fun x => bit x j == 1) ∘ v.code)).Perm
      (neighbors A v.l[j]!).toList := by
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).filter _) (nodup_toList _)).mpr
    intro a
    simp [neighbors,v.spec a j hj]
  exact (p.trans (q.map v.code)).map (fun x => smaller x j) |>.trans (by
    simp only [List.map_map,Function.comp_def,View.drop]; exact .refl _)

theorem View.hx (hk : S.card ≤ 5) {j : ℕ} (hj : j < S.card) :
    (del r j).2.2 = H A (flags (S.erase v.l[j]!)) ++ X A (S.erase v.l[j]!) v.l[j]! := by
  have ht : (S.erase v.l[j]!).card ≤ 5 := le_trans card_erase_le hk
  have p := (v.markedRows hk hj).map pop
  simp only [List.map_map,Function.comp_def,(v.drop hk hj).pop_degree ht] at p
  exact congrArg₂ List.append ((v.drop hk hj).histo_eq ht) (hist_perm p 4)
