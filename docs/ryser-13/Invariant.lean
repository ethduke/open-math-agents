import Canon
namespace Ryser13.Replay
open Finset Orbit Check13

theorem fold_bound {α β : Type} [LinearOrder β] (f : α → β) (l : List α) (b y : β) :
    y ≤ l.foldl (fun a x => min a (f x)) b ↔ y ≤ b ∧ ∀ x ∈ l, y ≤ f x := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [ih,and_assoc]

theorem best_bound (ts : List (Array ℕ)) (r y : Masks) :
    y ≤ best ts r ↔ y ≤ ordered r ∧ ∀ t ∈ ts, y ≤ transform t r := by
  have eq (a z : Masks) : (if z.lex a then z else a) = min a z := by
    simp only [List.lex_eq_true_iff_lt]
    split <;> rename_i h
    · exact (min_eq_right h.le).symm
    · exact (min_eq_left (le_of_not_gt h)).symm
  unfold best
  simp only [eq]
  exact fold_bound (fun t => transform t r) ts (ordered r) y

variable {A : Mat} {S : Sub} {r s : Masks} (v : View A S r) (u : View A S s)
include v u in
theorem best_le (hk : S.card ≤ 5) :
    best (tables S.card) r ≤ best (tables S.card) s := by
  have low (z : Masks) (w : View A S z) : best (tables S.card) r ≤ ordered z := by
    obtain ⟨t,ht,e,_⟩ := represent v w hk
    rw [← e]
    exact ((best_bound _ _ _).mp le_rfl).2 t ht
  refine (best_bound _ _ _).mpr ⟨low s u,fun t ht => ?_⟩
  obtain ⟨z,w,e,_⟩ := realize u hk ht
  rw [e]
  exact low z w

def orbitCode (k : ℕ) (r : Masks) (a : ℕ) :=
  lookup (label (tables k) r).2 a

theorem orbit_bound {k a : ℕ} (hk : k ≤ 4) (ha : a < 2^k) (r : Masks) (y : ℕ) :
    y ≤ orbitCode k r a ↔ y ≤ 32 ∧ ∀ t ∈ tables k, transform t r = best (tables k) r →
      y ≤ lookup t a := by
  have eq : ((tables k).headD #[]).size = 2^k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  unfold orbitCode lookup label
  simp only [eq,List.getElem?_toArray,List.getElem?_map,List.getElem?_range ha,
    Option.map_some,Option.getD_some]
  rw [fold_bound (fun t : Array ℕ => t[a]?.getD 0)]
  simp

theorem orbit_le (hk : S.card ≤ 4) (i : I) :
    orbitCode S.card r (v.code i) ≤ orbitCode S.card s (u.code i) := by
  have h := (orbit_bound hk (v.bound i) r _).mp le_rfl
  refine (orbit_bound hk (u.bound i) s _).mpr ⟨h.1,fun t ht e => ?_⟩
  obtain ⟨z,w,f,g⟩ := realize u (by omega) ht
  obtain ⟨t',ht',f',g'⟩ := represent v w (by omega)
  rw [g,← g']
  apply h.2 t' ht'
  rw [f',← f,e]
  exact le_antisymm (best_le u v (by omega)) (best_le v u (by omega))

theorem orbit_eq (hk : S.card ≤ 4) (i : I) :
    orbitCode S.card r (v.code i) = orbitCode S.card s (u.code i) :=
  le_antisymm (orbit_le v u hk i) (orbit_le u v hk i)
end Ryser13.Replay
#print axioms Ryser13.Replay.orbit_eq
