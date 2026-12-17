import Counts
import Check13

namespace Ryser13.Replay
open Finset Orbit Check13

def nf (s : ℕ) : ℤ := [0,0,-80,-2582,-1997984,-3897681,-9536963][s]?.getD 0
def tf (s : ℕ) : ℤ := [0,-74,-1056154,-2272972,-3039181,-3351740,-413736][s]?.getD 0
def ff (k : ℕ) : ℤ := [0,0,0,-76,-397038,-1685682][k]?.getD 0

def shape (m : Weights) (k : ℕ) := pattern m k (tables k) (tables (k-1))
def profiles := (level 4).filter (·.contains 15)

structure Minima (m : Weights) : Prop where
  N : ∀ s ≤ 6, ((histograms s).map (vertex m s)).min? = some (nf s)
  T : ∀ s ≤ 6, ((transitions s).map (fun p => step m s p.1 p.2)).min? = some (tf s)
  F : ∀ k, 1 ≤ k → k ≤ 5 → ((level k).map (shape m k)).min? = some (ff k)
  P : (profiles.map (profile m)).min? = some (-138178)

-- Select an actual representative. No assumption of uniqueness of canonical labels.
noncomputable def rep (xs : List Masks) (k : ℕ) (r : Masks) : Masks := by
  classical
  exact if h : ∃ t ∈ xs, Related k r t then Classical.choose h else r

theorem rep_spec {xs : List Masks} {k : ℕ} {r : Masks} (h : ∃ t ∈ xs, Related k r t) :
    rep xs k r ∈ xs ∧ Related k r (rep xs k r) := by
  unfold rep
  rw [dif_pos h]
  exact Classical.choose_spec h

def flags (S : Sub) (j : I) := decide (j ∈ S)
@[simp] theorem sel (S : Sub) : selected (flags S) = S := by
  ext i
  simp [selected,flags]

noncomputable def nsum (m : Weights) (A : Mat) (s : ℕ) : ℤ :=
  ∑ S ∈ sets s, vertex m s (H A (flags S))

noncomputable def tsum (m : Weights) (A : Mat) (s : ℕ) : ℤ :=
  ∑ S ∈ sets s, ∑ b ∈ univ \ S,
    step m s (H A (flags S)) ((List.range 4).map (incident A (flags S) b))

noncomputable def fsum (m : Weights) (A : Mat) (k : ℕ) : ℤ :=
  ∑ S ∈ sets k, shape m k (rep (level k) k (restriction A S.toList))

noncomputable def psum (m : Weights) (A : Mat) : ℤ :=
  ∑ b, profile m (rep profiles 4 (restriction A.transpose (neighbors A b).toList))

noncomputable def score (m : Weights) (A : Mat) : ℤ :=
  (∑ s ∈ range 7, (nsum m A s + tsum m A s)) +
  (∑ j ∈ range 5, fsum m A (j+1)) + psum m A

variable {m : Weights} {A : Mat} (ok : Minima m) (ha : Lambda A 4)

private theorem lower {α : Type} {xs : List α} {f : α → ℤ} {v : ℤ} {x : α}
    (h : (xs.map f).min? = some v) (hx : x ∈ xs) : v ≤ f x :=
  (List.min?_eq_some_iff.mp h).2 _ (List.mem_map.mpr ⟨_,hx,rfl⟩)

include ok ha in
theorem nbound (s : ℕ) (hs : s ≤ 6) :
    (Nat.choose 13 s : ℤ) * nf s ≤ nsum m A s := by
  have t : (Nat.choose 13 s : ℤ) * nf s = ∑ _S ∈ sets s, nf s := by simp [total]
  rw [t]
  apply sum_le_sum
  intro S hS
  have h := hist_coverage ha (flags S)
  rw [sel,(in_sets _ _).mp hS] at h
  exact lower (ok.N s hs) h

include ok ha in
theorem tbound (s : ℕ) (hs : s ≤ 6) :
    (Nat.choose 13 s : ℤ) * (↑(13-s : ℕ) * tf s) ≤ tsum m A s := by
  have t : (Nat.choose 13 s : ℤ) * (↑(13-s : ℕ) * tf s) =
      ∑ S ∈ sets s, ∑ _b ∈ univ \ S, tf s := by
    simp only [sum_const,nsmul_eq_mul,← sum_mul,← Nat.cast_sum,transition_total,Nat.cast_mul,mul_assoc]
  rw [t]
  apply sum_le_sum
  intro S hS
  apply sum_le_sum
  intro b hb
  have h := transition_coverage ha (flags S) b (by rw [sel]; exact (mem_sdiff.mp hb).2)
  rw [sel,(in_sets _ _).mp hS] at h
  have t0 := lower (ok.T s hs) h
  exact t0

include ok ha in
theorem fbound (k : ℕ) (hl : 1 ≤ k) (hk : k ≤ 5) :
    (Nat.choose 13 k : ℤ) * ff k ≤ fsum m A k := by
  have t : (Nat.choose 13 k : ℤ) * ff k = ∑ _S ∈ sets k, ff k := by simp [total]
  rw [t]
  apply sum_le_sum
  intro S hS
  have l : S.toList.length = k := by rw [length_toList,(in_sets _ _).mp hS]
  have h := matrix_coverage ha (nodup_toList S) (by omega)
  rw [l] at h
  exact lower (ok.F k hl hk) (rep_spec h).1

include ok ha in
theorem pbound : 13 * (-138178 : ℤ) ≤ psum m A := by
  have t : 13 * (-138178 : ℤ) = ∑ _b : I, (-138178 : ℤ) := by simp [I]
  rw [t]
  apply sum_le_sum
  intro b _
  exact lower ok.P (rep_spec (profile_coverage ha b)).1

theorem rounding :
    (∑ s ∈ range 7, ((Nat.choose 13 s : ℤ) * nf s +
      (Nat.choose 13 s : ℤ) * (↑(13-s : ℕ) * tf s))) +
    (∑ j ∈ range 5, (Nat.choose 13 (j+1) : ℤ) * ff (j+1)) +
    13 * (-138178 : ℤ) = -91709553364 := by decide +kernel

include ok ha in
theorem score_bound : -91709553364 ≤ score m A := by
  rw [← rounding]
  refine add_le_add (add_le_add (sum_le_sum ?_) (sum_le_sum ?_)) (pbound ok ha)
  · intro s hs
    exact add_le_add (nbound ok ha s (Nat.le_of_lt_succ (mem_range.mp hs))) (tbound ok ha s (Nat.le_of_lt_succ (mem_range.mp hs)))
  · intro j hj
    have := mem_range.mp hj
    exact fbound ok ha (j+1) (by omega) (by omega)

-- This is the cancellation equation still to prove for the concrete weights.
def Balance (m : Weights) (A : Mat) : Prop :=
  score m A + score m A.transpose =
    2 * (scale * (per A : ℤ) - base - slope * (cycles A : ℤ))

include ok ha in
theorem certified (eq : Balance m A) :
    3851999908328625413 + 743921398305055 * (cycles A : ℤ) ≤
      1000000000000000 * (per A : ℤ) := by
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  have h := add_le_add (score_bound ok ha) (score_bound ok ht)
  unfold Balance scale base slope at eq
  omega

include ok in
theorem minimum (eq : ∀ B, Lambda B 4 → Balance m B) :
    ∃ D : Mat, IsDesign D 4 1 ∧ ∀ B : Mat, Lambda B 4 → per D ≤ per B := by
  refine ⟨plane, design, fun B hb => ?_⟩
  have := certified ok hb (eq B hb)
  rw [plane_per]
  omega
end Ryser13.Replay
#print axioms Ryser13.Replay.score_bound
#print axioms Ryser13.Replay.minimum
