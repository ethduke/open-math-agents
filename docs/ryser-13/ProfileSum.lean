import Subs
namespace Ryser13.Replay
open Finset Orbit Check13
variable {A : Mat} (ha : Lambda A 4) {b : I} {r : Masks}
  (v : View A.transpose (neighbors A b) r)
noncomputable def profCost (A : Mat) (T : Sub) (b : I) :=
  w cert "prof" (T.card :: X A T b)
noncomputable def profMask (t : Masks) :=
  w cert "prof" (t.length :: histo 4 ((List.range 4).map fun j => (t.map fun x => bit x j).sum))

include ha in
theorem distinguished : v.code b = 15 := by
  have h := four ha b
  apply bits_ext (k := 4) (by decide) (by rw [← h];exact v.bound b) (by decide)
  intro j hj
  have hg : j < (neighbors A b).card := by omega
  rw [v.spec b j hg,Matrix.transpose_apply,(mem_filter.mp (v.at_mem hg)).2]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;> decide

include ha in
theorem otherRows : (r.erase 15).Perm ((univ.erase b).toList.map v.code) := by
  have p := v.rows.trans ((peel (mem_univ b)).map v.code)
  rw [List.map_cons,distinguished ha v] at p
  simpa using p.erase 15

include ha in
theorem profEq (T : Sub) (t : Masks) (p : t.Perm (T.toList.map v.code)) :
    profMask t = profCost A T b := by
  have len : t.length = T.card := by simpa using p.length_eq
  have h := four ha b
  have e : ((List.range 4).map fun j => (t.map fun x => bit x j).sum) =
      v.l.map (degree A (flags T)) := by
    have eq := congrArg (List.map (degree A (flags T))) (mapIndex v.l (v.len.trans h))
    rw [List.map_map] at eq
    rw [← eq]
    apply List.map_congr_left
    intro j hj
    have hg : j < (neighbors A b).card := by rw [h]; exact List.mem_range.mp hj
    have a := List.sum_toFinset (A v.l[j]!) (nodup_toList T)
    rw [toList_toFinset] at a
    rw [(p.map (fun x => bit x j)).sum_eq,List.map_map]
    simp only [Function.comp_def,v.spec _ j hg,Matrix.transpose_apply,degree,sel,a]
  unfold profMask profCost
  rw [len,e,hist_perm (v.cols.map (degree A (flags T)))]
  rfl

noncomputable def star (A : Mat) (S : Sub) := w cert "star" (H A (flags S))
noncomputable def back (A : Mat) (S : Sub) (b : I) :=
  w cert "starback" (H A (flags (S.erase b)) ++ X A (S.erase b) b)
noncomputable def both (A : Mat) (S : Sub) := star A S + ∑ i ∈ S, back A S i

include ha v in
theorem profileEq : profile cert r = both A.transpose (neighbors A b) +
    ∑ T ∈ chooseUpTo (univ.erase b) 6, profCost A T b := by
  have h := four ha b
  have hk : (neighbors A b).card ≤ 5 := by omega
  unfold profile both star
  apply congrArg₂ (· + ·)
  · rw [v.histo_eq hk]
    congr 1
    rw [← h]
    apply v.sum_cols
    intro j hj
    rw [v.hx hk hj]
    rfl
  · exact subset_sum (otherRows ha v) profMask (fun T => profCost A T b)
      (fun T _ => profEq ha v T)

noncomputable def rewards (A : Mat) := ∑ i, both A (neighbors A.transpose i)
include ha in
theorem profile_total : psum cert A = rewards A.transpose + ∑ s ∈ range 7, bill (profCost A) s := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  unfold rewards bill
  rw [Matrix.transpose_transpose,sumUpToSix,swap_point,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : Related 4 (restriction A.transpose (neighbors A i).toList)
      (rep profiles 4 (restriction A.transpose (neighbors A i).toList)) :=
    (rep_spec (profile_coverage ha i)).2
  have q := four ha i
  have p : Related (neighbors A i).card (restriction A.transpose (neighbors A i).toList)
      (rep profiles 4 (restriction A.transpose (neighbors A i).toList)) := by rwa [q]
  obtain ⟨u⟩ := view_exists ht (by omega) p
  exact profileEq ha u
