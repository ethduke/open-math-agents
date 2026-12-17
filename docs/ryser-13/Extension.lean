import Invariant
import RectCancel
namespace Ryser13.Replay
open Finset Orbit Check13
variable {A : Mat} {S : Sub} {r : Masks} (ha : Lambda A 4) (v : View A S r)

noncomputable def base (A : Mat) (S : Sub) :=
  best (tables S.card) (restriction A S.toList)
noncomputable def unitCost (A : Mat) (S : Sub) :=
  extend cert (base A S) (-1)
noncomputable def rowCost (A : Mat) (S : Sub) (i : I) :=
  extend cert (base A S) (Int.ofNat (orbitCode S.card (restriction A S.toList) (encode A S.toList i)))
noncomputable def extra (A : Mat) (S : Sub) (b : I) :=
  unitCost A S + ∑ i ∈ neighbors A b, rowCost A S i
noncomputable def charge (A : Mat) (S : Sub) (b : I) :=
  w cert "shape" (S.card :: (H A (flags S) ++ X A S b))

theorem list_sum {T : Sub} {f : I → ℕ} (p : r.Perm (T.toList.map f)) (g : ℕ → ℤ) :
    (r.map g).sum = ∑ i ∈ T, g (f i) := by
  have e := List.sum_toFinset (fun i => g (f i)) (nodup_toList T)
  rw [toList_toFinset] at e
  rw [(p.map g).sum_eq,List.map_map,e]
  rfl

include ha v in
theorem key_eq (hk : S.card ≤ 4) : best (tables S.card) r = base A S := by
  let u := rawView ha S (by omega)
  exact le_antisymm (best_le v u (by omega)) (best_le u v (by omega))

include ha in
theorem price_eq (hk : S.card ≤ 4) (i : I) :
    extend cert (base A S) (Int.ofNat (orbitCode S.card r (v.code i))) = rowCost A S i := by
  rw [orbit_eq v (rawView ha S (by omega)) hk]
  rfl

include ha v in
theorem extension_out (hk : S.card ≤ 4) :
    (13-(S.card : ℤ))*extend cert (best (tables S.card) r) (-1) +
    (r.map (fun x => (4-(pop x : ℤ))*extend cert (best (tables S.card) r)
      (Int.ofNat (orbitCode S.card r x)))).sum =
    ∑ b ∈ univ \ S, extra A S b := by
  rw [key_eq ha v hk,list_sum v.rows]
  simp only [v.pop_degree (by omega),price_eq ha v hk,extra,onNeighbors ha,sum_add_distrib,
    sum_const,nsmul_eq_mul,weighted_edges ha,degree,sel,Nat.cast_sum]
  have h : (univ \ S).card = 13 - S.card := by simp [card_sdiff_of_subset (subset_univ _),I]
  rw [h,Nat.cast_sub (by omega)]
  rfl

include ha v in
theorem extension_in (hk : S.card ≤ 4) {t : Masks} {b : I}
    (p : t.Perm ((neighbors A b).toList.map v.code)) :
    extend cert (best (tables S.card) r) (-1) +
      (t.map (fun x => extend cert (best (tables S.card) r)
        (Int.ofNat (orbitCode S.card r x)))).sum = extra A S b := by
  rw [key_eq ha v hk,list_sum p]
  simp only [price_eq ha v hk]
  rfl

theorem View.sum_cols (g : I → ℤ) (f : ℕ → ℤ) (hf : ∀ j < S.card, f j = g v.l[j]!) :
    ((List.range S.card).map f).sum = ∑ b ∈ S, g b := by
  have e := List.sum_toFinset g (nodup_toList S)
  rw [toList_toFinset] at e
  rw [e,← (v.cols.map g).sum_eq]
  have q := congrArg (List.map g) (mapIndex v.l v.len)
  rw [List.map_map] at q
  rw [← q]
  exact congrArg List.sum (List.map_congr_left fun j hj => hf j (List.mem_range.mp hj))

include ha v in
theorem shape_eq (hk : S.card ≤ 5) :
    shape cert S.card r =
      (if S.card < 5 then ∑ b ∈ univ \ S, extra A S b else 0) -
      ∑ b ∈ S, (charge A (S.erase b) b + if S.card = 1 then 0 else extra A (S.erase b) b) := by
  unfold shape pattern
  apply congrArg₂ (· - ·)
  · split
    · exact extension_out ha v (by omega)
    · rfl
  · apply v.sum_cols
    intro j hj
    simp only [beq_iff_eq,v.hx hk hj]
    have e := card_erase_of_mem (v.at_mem hj)
    unfold charge
    rw [e]
    congr 1
    split
    · rfl
    · have h := extension_in ha (v.drop hk hj) (by omega) (v.markedRows hk hj)
      unfold orbitCode lookup at h
      rw [e] at h
      exact h
