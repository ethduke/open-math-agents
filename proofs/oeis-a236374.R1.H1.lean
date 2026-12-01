import OMAReductions.R_oeis_a236374_R1
import Mathlib

/-! # A236374 for 31 < n ≤ 100

For each `n` in the range an explicit `k` is given. Then `m = φ(k)/2 + φ(n-k)/8` is one of
3, 7, 12 or 15, and `2^(m-1) φ(m) - 1` is the corresponding prime 7, 383, 8191 or 131071.
The totients are evaluated by the kernel. -/

namespace OMA.Proof_oeis_a236374_R1_H1

open OMA.S_oeis_a236374

theorem good_of (n k m : ℕ) (h8 : 8 ∣ 4 * Nat.totient k + Nat.totient (n - k))
    (hm : (4 * Nat.totient k + Nat.totient (n - k)) / 8 = m)
    (hp : (2 ^ (m - 1) * Nat.totient m - 1).Prime) : Good n k := by
  refine ⟨h8, ?_⟩
  rw [hm]
  exact hp

theorem p3 : (2 ^ (3 - 1) * Nat.totient 3 - 1).Prime := by
  rw [show Nat.totient 3 = 2 by decide +kernel]; norm_num

theorem p7 : (2 ^ (7 - 1) * Nat.totient 7 - 1).Prime := by
  rw [show Nat.totient 7 = 6 by decide +kernel]; norm_num

theorem p12 : (2 ^ (12 - 1) * Nat.totient 12 - 1).Prime := by
  rw [show Nat.totient 12 = 4 by decide +kernel]; norm_num

theorem p15 : (2 ^ (15 - 1) * Nat.totient 15 - 1).Prime := by
  rw [show Nat.totient 15 = 8 by decide +kernel]; norm_num

/-- The witness `k` for each `n`, with its value of `m`. -/
theorem witness (n : ℕ) (h1 : 31 < n) (h2 : n ≤ 100) : ∃ k, 0 < k ∧ k < n ∧ Good n k := by
  interval_cases n
  · exact ⟨8, by norm_num, by norm_num, good_of 32 8 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨13, by norm_num, by norm_num, good_of 33 13 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨1, by norm_num, by norm_num, good_of 34 1 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨2, by norm_num, by norm_num, good_of 35 2 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨4, by norm_num, by norm_num, good_of 36 4 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨3, by norm_num, by norm_num, good_of 37 3 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨4, by norm_num, by norm_num, good_of 38 4 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨22, by norm_num, by norm_num, good_of 39 22 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨6, by norm_num, by norm_num, good_of 40 6 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨21, by norm_num, by norm_num, good_of 41 21 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨12, by norm_num, by norm_num, good_of 42 12 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨3, by norm_num, by norm_num, good_of 43 3 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨4, by norm_num, by norm_num, good_of 44 4 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨1, by norm_num, by norm_num, good_of 45 1 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨2, by norm_num, by norm_num, good_of 46 2 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨23, by norm_num, by norm_num, good_of 47 23 12 (by decide +kernel) (by decide +kernel) p12⟩
  · exact ⟨28, by norm_num, by norm_num, good_of 48 28 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨8, by norm_num, by norm_num, good_of 49 8 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨15, by norm_num, by norm_num, good_of 50 15 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨1, by norm_num, by norm_num, good_of 51 1 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨2, by norm_num, by norm_num, good_of 52 2 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨12, by norm_num, by norm_num, good_of 53 12 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨6, by norm_num, by norm_num, good_of 54 6 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨2, by norm_num, by norm_num, good_of 55 2 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨22, by norm_num, by norm_num, good_of 56 22 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨42, by norm_num, by norm_num, good_of 57 42 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨7, by norm_num, by norm_num, good_of 58 7 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨11, by norm_num, by norm_num, good_of 59 11 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨5, by norm_num, by norm_num, good_of 60 5 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨16, by norm_num, by norm_num, good_of 61 16 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨22, by norm_num, by norm_num, good_of 62 22 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨3, by norm_num, by norm_num, good_of 63 3 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨4, by norm_num, by norm_num, good_of 64 4 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨10, by norm_num, by norm_num, good_of 65 10 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨6, by norm_num, by norm_num, good_of 66 6 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨1, by norm_num, by norm_num, good_of 67 1 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨2, by norm_num, by norm_num, good_of 68 2 3 (by decide +kernel) (by decide +kernel) p3⟩
  · exact ⟨4, by norm_num, by norm_num, good_of 69 4 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨22, by norm_num, by norm_num, good_of 70 22 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨6, by norm_num, by norm_num, good_of 71 6 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨16, by norm_num, by norm_num, good_of 72 16 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨9, by norm_num, by norm_num, good_of 73 9 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨23, by norm_num, by norm_num, good_of 74 23 15 (by decide +kernel) (by decide +kernel) p15⟩
  · exact ⟨7, by norm_num, by norm_num, good_of 75 7 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨20, by norm_num, by norm_num, good_of 76 20 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨9, by norm_num, by norm_num, good_of 77 9 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨14, by norm_num, by norm_num, good_of 78 14 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨27, by norm_num, by norm_num, good_of 79 27 12 (by decide +kernel) (by decide +kernel) p12⟩
  · exact ⟨5, by norm_num, by norm_num, good_of 80 5 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨17, by norm_num, by norm_num, good_of 81 17 12 (by decide +kernel) (by decide +kernel) p12⟩
  · exact ⟨14, by norm_num, by norm_num, good_of 82 14 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨8, by norm_num, by norm_num, good_of 83 8 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨44, by norm_num, by norm_num, good_of 84 44 12 (by decide +kernel) (by decide +kernel) p12⟩
  · exact ⟨10, by norm_num, by norm_num, good_of 85 10 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨16, by norm_num, by norm_num, good_of 86 16 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨5, by norm_num, by norm_num, good_of 87 5 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨16, by norm_num, by norm_num, good_of 88 16 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨9, by norm_num, by norm_num, good_of 89 9 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨8, by norm_num, by norm_num, good_of 90 8 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨18, by norm_num, by norm_num, good_of 91 18 12 (by decide +kernel) (by decide +kernel) p12⟩
  · exact ⟨10, by norm_num, by norm_num, good_of 92 10 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨5, by norm_num, by norm_num, good_of 93 5 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨12, by norm_num, by norm_num, good_of 94 12 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨6, by norm_num, by norm_num, good_of 95 6 12 (by decide +kernel) (by decide +kernel) p12⟩
  · exact ⟨8, by norm_num, by norm_num, good_of 96 8 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨17, by norm_num, by norm_num, good_of 97 17 12 (by decide +kernel) (by decide +kernel) p12⟩
  · exact ⟨10, by norm_num, by norm_num, good_of 98 10 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨15, by norm_num, by norm_num, good_of 99 15 7 (by decide +kernel) (by decide +kernel) p7⟩
  · exact ⟨12, by norm_num, by norm_num, good_of 100 12 7 (by decide +kernel) (by decide +kernel) p7⟩

end OMA.Proof_oeis_a236374_R1_H1

theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n h2 h1
  exact OMA.Proof_oeis_a236374_R1_H1.witness n h1 h2
