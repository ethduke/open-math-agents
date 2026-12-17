import Marked
namespace Ryser13.Replay
open Orbit Check13 Finset

-- Separate the three possible additional neighbors from the nine other rows.
theorem decompose (B : Sub) (i : I) (hi : i ∈ B) (size : B.card = 4)
    (f : Sub → ℤ) :
    (∑ T ∈ chooseUpTo (univ.erase i) 6, f T) =
    ∑ L ∈ chooseUpTo (B.erase i) 3, ∑ R ∈ chooseUpTo (univ \ B) 6,
        if L.card + R.card > 6 then 0 else f (L ∪ R) := by
  rw [splitChoices _ B]
  have e : univ.erase i ∩ B = B.erase i := by ext j; simp
  have e' : univ.erase i \ B = univ \ B := by
    ext j
    simp only [mem_sdiff,mem_erase,mem_univ,true_and,and_true]
    grind
  have c : (B.erase i).card = 3 := by rw [card_erase_of_mem hi,size]
  have eq : chooseUpTo (B.erase i) 6 = chooseUpTo (B.erase i) 3 := by
    ext T
    simp only [choose_mem]
    exact and_congr_right fun h => by have := card_le_card h; omega
  rw [e,e',eq]
  apply sum_congr rfl
  intro L hL
  have hl := (choose_mem.mp hL).2
  have eq : chooseUpTo (univ \ B) (6-L.card) =
      (chooseUpTo (univ \ B) 6).filter (fun R => ¬ L.card + R.card > 6) := by
    ext R
    simp only [mem_filter,choose_mem]
    grind
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro R _
  split <;> simp_all

theorem marked_terms {A : Mat} (ha : Lambda A 4) (S : Sub) (b : I) (hb : b ∉ S)
    (i : I) (hi : i ∈ neighbors A b) (m : Weights) (s : ℕ) :
    inner m s (degree A (flags S) i)
      (removeOne (X A S b) (degree A (flags S) i))
      (outside (H A (flags S)) (X A S b)) =
    ∑ T ∈ chooseUpTo (univ.erase i) 6, markWeight m s (degree A (flags S) i)
      T.card (∑ a ∈ T, A a b) (rectangle A S T) := by
  have bound (a : I) (h : a ∈ (neighbors A b).erase i) :
      0 ≤ degree A (flags S) a ∧ degree A (flags S) a < 0+4 :=
    ⟨Nat.zero_le _,free ha S b hb a (mem_erase.mp h).2⟩
  have bound' (a : I) (_ : a ∈ univ \ neighbors A b) :
      0 ≤ degree A (flags S) a ∧ degree A (flags S) a < 0+5 :=
    ⟨Nat.zero_le _,Nat.lt_succ_of_le (deg_le ha _ a).1⟩
  rw [inner,inner_hist S b hi,outer_hist ha S b hb,tally_eq _ _ _ _ _ _ bound,
      decompose _ i hi (four ha b)]
  apply sum_congr rfl
  intro L hl
  rw [tally_eq _ _ _ _ _ _ bound']
  apply sum_congr rfl
  intro R hr
  have l (a : I) (h : a ∈ L) := (mem_erase.mp ((choose_mem.mp hl).1 h)).2
  have r (a : I) (h : a ∈ R) := (mem_sdiff.mp ((choose_mem.mp hr).1 h)).2
  have dis : Disjoint L R := disjoint_left.mpr fun a p q => r a q (l a p)
  have u : (∑ a ∈ L ∪ R, A a b) = L.card := by
    rw [sum_union dis,sum_eq_card_nsmul (b := 1) (fun a h => (mem_filter.mp (l a h)).2),
      sum_eq_zero (s := R),smul_eq_mul,mul_one,add_zero]
    intro a h
    exact (ha.1 a b).resolve_right (fun e => r a h (mem_filter.mpr ⟨mem_univ _,e⟩))
  rw [u,card_union_of_disjoint dis,rectangle,sum_union dis]
  simp only [degree,sel]

theorem marked_expansion {A : Mat} (ha : Lambda A 4) (S : Sub) (b : I) (hb : b ∉ S)
    (m : Weights) (s : ℕ) :
    markedPart m s (H A (flags S)) (X A S b) =
    ∑ i ∈ neighbors A b, ∑ T ∈ chooseUpTo (univ.erase i) 6,
      markWeight m s (degree A (flags S) i) T.card (∑ a ∈ T, A a b) (rectangle A S T) := by
  rw [marked_dot,dotX ha S b hb]
  exact sum_congr rfl fun i hi => marked_terms ha S b hb i hi m s

end Ryser13.Replay
#print axioms Ryser13.Replay.marked_expansion
