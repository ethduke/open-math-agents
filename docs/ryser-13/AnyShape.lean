import Extension
namespace Ryser13.Replay
open Orbit Check13 Finset
variable {S : Sub} {A : Mat} {r s : Masks}
noncomputable def transfer (v : View A S r) (b : I) :=
  extend cert (best (tables S.card) r) (-1) +
    ∑ i ∈ neighbors A b, extend cert (best (tables S.card) r)
      (Int.ofNat (orbitCode S.card r (v.code i)))
noncomputable def localFee (A : Mat) (S : Sub) (b : I) : ℤ := by
  classical
  exact if h : Nonempty (Σ z : Masks, View A S z) then
    transfer (Classical.choice h).2 b else 0

theorem fee_eq (v : View A S r) (hk : S.card ≤ 4) (b : I) :
    localFee A S b = transfer v b := by
  have h : Nonempty (Σ z : Masks, View A S z) := ⟨⟨_,v⟩⟩
  let u := (Classical.choice h).2
  have e := le_antisymm (best_le u v (by omega)) (best_le v u (by omega))
  rw [localFee,dif_pos h]
  change transfer u b = _
  simp only [transfer,e,orbit_eq u v hk]

theorem cost_eq (v : View A S r) (hs : S.card = 5) :
    shape cert S.card r = 0 - ∑ b ∈ S, (charge A (S.erase b) b + localFee A (S.erase b) b) := by
  have hk : S.card ≤ 5 := by omega
  unfold shape pattern
  rw [if_neg (by omega)]
  apply congrArg (fun t : ℤ => 0 - t)
  apply v.sum_cols
  intro j hj
  have e := card_erase_of_mem (v.at_mem hj)
  simp only [beq_iff_eq,v.hx hk hj,if_neg (show S.card ≠ 1 by omega)]
  rw [fee_eq (v.drop hk hj) (by omega),list_sum (v.markedRows hk hj)]
  unfold charge transfer orbitCode lookup
  rw [e]
  rfl

theorem view_move (v : View A S r) (hk : S.card = 5) (e : Related 5 r s) :
    Nonempty (View A S s) := by
  rw [← hk] at e
  induction e with
  | rows p => exact ⟨{v with rows := p.symm.trans v.rows}⟩
  | cols _ p hp => exact ⟨v.relabel (by omega) p hp⟩
  | trans _ _ ih jh =>
    obtain ⟨w⟩ := ih v
    exact jh w

theorem any_view (hr : bounded 5 r) (hlen : r.length = 13) :
    ∃ A : Mat, ∃ S : Sub, S.card = 5 ∧ Nonempty (View A S r) := by
  let S : Sub := {0,1,2,3,4}
  have hs : S.card = 5 := by decide
  let l := (univ : Sub).toList
  let c := fun i => r[l.idxOf i]!
  have hl : l.length = 13 := by simp [l,I]
  have h (i : I) : l.idxOf i < r.length := by
    rw [show r.length = l.length by omega,List.idxOf_lt_length_iff]
    simp [l]
  let A : Mat := Matrix.of (fun i j => bit (c i) (S.toList.idxOf j))
  refine ⟨A,S,hs,⟨⟨S.toList,c,.refl _,?_,?_,?_⟩⟩⟩
  · apply List.Perm.of_eq
    apply List.ext_getElem (by rw [List.length_map,hlen];exact hl.symm)
    intro i hi hi'
    rw [List.getElem_map]
    change r[i] = r[l.idxOf l[i]]!
    rw [(nodup_toList _).idxOf_getElem i _,getElem!_pos r i hi]
  · intro i
    rw [hs]
    apply hr
    dsimp only [c]
    rw [getElem!_pos r (l.idxOf i) (h i)]
    exact List.getElem_mem _
  · intro i j hj
    have hj' : j < S.toList.length := by simpa
    simp only [A,Matrix.of_apply,getElem!_pos S.toList j hj',
      (nodup_toList _).idxOf_getElem j hj']

theorem fifth_invariant {t : Masks} (h : bounded 5 r) (l : r.length = 13)
    (a : Related 5 r s) (b : Related 5 r t) : shape cert 5 s = shape cert 5 t := by
  obtain ⟨B,U,hu,⟨v⟩⟩ := any_view h l
  obtain ⟨u⟩ := view_move v hu a
  obtain ⟨w⟩ := view_move v hu b
  have e := (cost_eq u hu).trans (cost_eq w hu).symm
  rwa [hu] at e
