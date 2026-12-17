import ProfileSum
namespace Ryser13.Replay
open Finset Orbit Check13
variable {A : Mat} (ha : Lambda A 4)

include ha in
theorem support_iff {S : Sub} (hs : S.card = 4) (i : I) :
    degree A (flags S) i = 4 ↔ neighbors A.transpose i = S := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  constructor
  · intro e
    apply eq_of_subset_of_card_le _ (by rw [hs,four ht])
    intro b hb
    by_contra ne
    have q := free ha S b ne i (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩)
    omega
  · intro e
    rw [degree,sel,← e,neighbors,sum_filter,← ha.2.1 i]
    apply sum_congr rfl
    intro j _
    rcases ha.1 i j with h|h <;> simp [h]

def freq (A : Mat) (S : Sub) := (univ.filter fun i => neighbors A.transpose i = S).card

include ha in
theorem support_fourth {S : Sub} (hs : S.card = 4) : (H A (flags S))[4]! = freq A S := by
  unfold H
  rw [getElem!_pos _ 4 (by simp),List.getElem_map,List.getElem_range]
  simp only [hist,support_iff ha hs,freq]

include ha in
theorem support_third {S : Sub} (hs : S.card = 4) {b : I} (hb : b ∈ S) :
    (X A (S.erase b) b)[3]! = freq A S := by
  unfold X
  rw [getElem!_pos _ 3 (by simp),List.getElem_map,List.getElem_range]
  unfold incident freq
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,← support_iff ha hs,degree,sel]
  simp only [neighbors,mem_filter,mem_univ,true_and]
  have q := sum_erase_add _ (A i) hb
  have le := (deg_le ha (flags (S.erase b)) i).2
  rw [degree,sel,card_erase_of_mem hb,hs] at le
  rcases ha.1 i b with h|h <;> omega

include ha in
theorem rewards_total : rewards A = ∑ S ∈ sets 4, (freq A S : ℤ) * both A S := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  have h (i : I) (_ : i ∈ univ) : neighbors A.transpose i ∈ sets 4 := (in_sets _ _).mpr (four ht i)
  unfold rewards
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro S _
  rw [sum_eq_card_nsmul (b := both A S),nsmul_eq_mul]
  · rfl
  · intro i hi
    rw [(mem_filter.mp hi).2]

noncomputable def retro (A : Mat) (S : Sub) (b : I) :=
  (X A S b)[3]! * w cert "starback" (H A (flags S) ++ X A S b)
noncomputable def directStar (A : Mat) (S : Sub) := ((H A (flags S))[4]! : ℤ) * star A S

include ha in
theorem star_total : (∑ S ∈ sets 4, directStar A S) + bill (retro A) 3 = rewards A := by
  rw [rewards_total ha,bill,deletion,← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  have h := (in_sets _ _).mp hs
  rw [directStar,support_fourth ha h,both,mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro b hb
  unfold retro
  rw [support_third ha h hb]
  rfl
