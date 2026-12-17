import Net

namespace Ryser13.Replay
open Finset Orbit Check13

def chooseUpTo (S : Sub) (n : ℕ) := S.powerset.filter (fun s => s.card ≤ n)
@[simp] theorem choose_mem {S U : Sub} {n : ℕ} :
    U ∈ chooseUpTo S n ↔ U ⊆ S ∧ U.card ≤ n := by simp [chooseUpTo]

theorem splitChoices (S B : Sub) (n : ℕ) (f : Sub → ℤ) :
    (∑ U ∈ chooseUpTo S n, f U) =
    ∑ L ∈ chooseUpTo (S ∩ B) n, ∑ R ∈ chooseUpTo (S \ B) (n-L.card), f (L ∪ R) := by
  rw [sum_sigma']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun U _ => ⟨U ∩ B,U \ B⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨L,R⟩ hp
    simp only [mem_sigma,choose_mem] at hp ⊢
    have d : Disjoint L R := disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp (hp.2.1 b)).2 (mem_inter.mp (hp.1.1 a)).2
    rw [card_union_of_disjoint d]
    exact ⟨union_subset (hp.1.1.trans inter_subset_left) (hp.2.1.trans sdiff_subset),by omega⟩
  · intro U h
    obtain ⟨p,q⟩ := choose_mem.mp h
    have d : Disjoint (U \ B) (U ∩ B) := disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp a).2 (mem_inter.mp b).2
    have c := card_union_of_disjoint d
    rw [sdiff_union_inter] at c
    simp only [mem_sigma,choose_mem]
    exact ⟨⟨inter_subset_inter p (Subset.refl _),by omega⟩,
      ⟨sdiff_subset_sdiff p (Subset.refl _),by omega⟩⟩
  · rintro ⟨L,R⟩ hp
    simp only [mem_sigma,choose_mem] at hp
    have l : ∀ i ∈ L, i ∈ B := fun _ hi => (mem_inter.mp (hp.1.1 hi)).2
    have r : ∀ i ∈ R, i ∉ B := fun _ hi => (mem_sdiff.mp (hp.2.1 hi)).2
    suffices (L ∪ R) ∩ B = L ∧ (L ∪ R) \ B = R by simp [this.1,this.2]
    constructor <;> ext i <;> simp only [mem_inter,mem_union,mem_sdiff] <;> grind
  · intro U _
    exact (union_comm _ _).trans (sdiff_union_inter U B)
  · intros; rfl

theorem byCard (S : Sub) (n : ℕ) (f : Sub → ℤ) :
    (∑ U ∈ chooseUpTo S n, f U) =
    ∑ j ∈ range (min S.card n + 1), ∑ U ∈ powersetCard j S, f U := by
  have m (U : Sub) (hu : U ∈ chooseUpTo S n) : U.card ∈ range (min S.card n + 1) := by
    obtain ⟨a,b⟩ := choose_mem.mp hu
    exact mem_range.mpr (Nat.lt_succ_of_le (le_min (card_le_card a) b))
  rw [← sum_fiberwise_of_maps_to m]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  apply sum_congr _ (fun _ _ => rfl)
  ext U
  simp only [mem_filter,choose_mem,mem_powersetCard]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩

def tally (r : Masks) (j n : ℕ) (f : ℕ → ℕ → ℤ) :=
  ((picks r j n).map fun (c,v,u) => (u : ℤ)*f c v).sum

theorem flatSum {α β : Type} (xs : List α) (g : α → List β) (f : β → ℤ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs <;> simp_all

theorem tally_cons (a : ℕ) (r : Masks) (j n : ℕ) (f : ℕ → ℕ → ℤ) :
    tally (a::r) j n f = ∑ b ∈ range (min a n + 1), (a.choose b : ℤ) *
      tally r (j+1) (n-b) (fun k v => f (b+k) (j*b+v)) := by
  unfold tally
  rw [picks,flatSum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply sum_congr rfl
  intro b _
  simp only [List.map_map,Function.comp_def,Nat.cast_mul,mul_assoc]
  induction picks r (j+1) (n-b) with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨c,v,u⟩
    simp only [List.map_cons,List.sum_cons,mul_add,ih]

def bins (d : I → ℕ) (S : Sub) (j : ℕ) := (S.filter fun i => d i = j).card
def distribution (d : I → ℕ) (S : Sub) (j n : ℕ) :=
  (List.range n).map (fun k => bins d S (j+k))

theorem distribution_step (d : I → ℕ) (S : Sub) (j l : ℕ) :
    distribution d S j (l+1) =
    bins d S j :: distribution d (S \ (univ.filter fun i => d i = j)) (j+1) l := by
  unfold distribution
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply]
  unfold bins
  congr 1
  ext i
  simp only [mem_filter,mem_sdiff,mem_univ,true_and]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨⟨p,by omega⟩,by omega⟩
  · rintro ⟨⟨p,_⟩,q⟩
    exact ⟨p,by omega⟩

theorem tally_eq (d : I → ℕ) (S : Sub) (j l n : ℕ) (f : ℕ → ℕ → ℤ)
    (hd : ∀ i ∈ S, j ≤ d i ∧ d i < j+l) :
    tally (distribution d S j l) j n f =
      ∑ U ∈ chooseUpTo S n, f U.card (∑ i ∈ U, d i) := by
  induction l generalizing S j n f with
  | zero =>
    have e : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have := hd i hi
      omega
    subst S
    simp [chooseUpTo,tally,distribution,picks,sum_filter]
  | succ l ih =>
    let B := univ.filter (fun i => d i = j)
    have he : bins d S j = (S ∩ B).card := by
      unfold bins
      congr 1
      ext i
      simp [B]
    have lo (i : I) (hi : i ∈ S \ B) : j+1 ≤ d i ∧ d i < j+1+l := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      have := hd i a
      simp [B] at b
      omega
    rw [distribution_step,tally_cons,he,splitChoices S B,byCard]
    apply sum_congr rfl
    intro c _
    rw [ih _ _ _ _ lo]
    rw [← card_powersetCard,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro L hL
    obtain ⟨hl,ec⟩ := mem_powersetCard.mp hL
    subst c
    apply sum_congr rfl
    intro R hR
    have hr := (choose_mem.mp hR).1
    have dis : Disjoint L R := disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp (hr b)).2 (mem_inter.mp (hl a)).2
    have e : (∑ i ∈ L, d i) = j*L.card := by
      rw [sum_eq_card_nsmul (b := j),smul_eq_mul,Nat.mul_comm]
      exact fun _ hi => (mem_filter.mp (mem_inter.mp (hl hi)).2).2
    rw [card_union_of_disjoint dis,sum_union dis,e]

end Ryser13.Replay
#print axioms Ryser13.Replay.tally_eq
