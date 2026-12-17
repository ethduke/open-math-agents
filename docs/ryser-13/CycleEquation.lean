import Residual
namespace Ryser13.Replay
open Finset
open scoped Classical

noncomputable def shared (A : Mat) (S : Sub) : Sub := univ.filter fun i => ∀ j ∈ S, A i j = 1

theorem hist_two {A : Mat} (ha : Lambda A 4) {S : Sub} (hs : S ∈ sets 2) :
    hist A (flags S) 2 = (shared A S).card := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ((in_sets _ _).mp hs)
  unfold hist shared
  congr 1
  ext a
  simp only [degree,sel,sum_pair hij,mem_filter,mem_univ,true_and]
  rcases ha.1 a i with hi|hi <;> rcases ha.1 a j with hj|hj <;> simp [hi,hj]

theorem cycle_pairs {A : Mat} (ha : Lambda A 4) :
    cycles A = ∑ S ∈ sets 2, (shared A.transpose S).card.choose 2 := by
  unfold cycles
  rw [sum_sigma']
  refine sum_bij (fun p _ => {p.1,p.2}) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp at hp
    exact (in_sets _ _).mpr (card_pair (ne_of_lt hp))
  · rintro ⟨i,j⟩ hp ⟨a,b⟩ hq e
    change ({i,j} : Sub) = {a,b} at e
    have x : i ∈ ({a,b} : Sub) := by rw [← e]; simp
    have y : j ∈ ({a,b} : Sub) := by rw [← e]; simp
    simp at hp hq x y
    unfold I at *
    have hi : i = a := by omega
    have hj : j = b := by omega
    rw [hi,hj]
  · intro S hs
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ((in_sets _ _).mp hs)
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨⟨i,j⟩,by simp [h],rfl⟩
    · exact ⟨⟨j,i⟩,by simp [h],pair_comm _ _⟩
  · rintro ⟨i,j⟩ _
    change (overlap A i j).choose 2 = (shared A.transpose {i,j}).card.choose 2
    suffices overlap A i j = (shared A.transpose {i,j}).card by rw [this]
    unfold shared
    refine Eq.trans ?_ (sum_boole (R := ℕ) _ univ)
    apply sum_congr rfl
    intro a _
    rcases ha.1 i a with hi|hi <;> rcases ha.1 j a with hj|hj <;> simp [hi,hj]

theorem shared_sum (A : Mat) :
    ∑ S ∈ sets 2, (shared A S).card.choose 2 =
      ∑ S ∈ sets 2, ∑ T ∈ sets 2, if T ⊆ shared A S then (1 : ℕ) else 0 := by
  apply sum_congr rfl
  intro S _
  have eq : (sets 2).filter (fun T => T ⊆ shared A S) = powersetCard 2 (shared A S) := by
    ext T
    simp [and_comm]
  rw [sum_boole,eq,card_powersetCard,Nat.cast_id]

theorem cycle_equation {A : Mat} (ha : Lambda A 4) :
    ∑ S ∈ sets 2, (hist A (flags S) 2).choose 2 = cycles A := by
  rw [cycle_pairs ha,shared_sum]
  calc
    _ = ∑ S ∈ sets 2, (shared A S).card.choose 2 := by
      apply sum_congr rfl
      intro S hs
      rw [hist_two ha hs]
    _ = _ := by
      rw [shared_sum,sum_comm]
      apply sum_congr rfl
      intro T _
      apply sum_congr rfl
      intro S _
      have iff : T ⊆ shared A S ↔ S ⊆ shared A.transpose T := by
        constructor
        · intro h j hj
          exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp (h hi)).2 j hj⟩
        · intro h i hi
          exact mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp (h hj)).2 i hi⟩
      simp only [iff]
end Ryser13.Replay
#print axioms Ryser13.Replay.cycle_equation
