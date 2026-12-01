import OMAReductions.R_Erdos366_erdos_366_R3

/-!
# A square-cube fullness criterion

Step `Erdos366.erdos_366.R3.H1`: for positive `A, B, X, Y`, `A^3 X^2` is `2`-full, and if
`B^2 Y` is `2`-full then `B^3 Y^2` is `3`-full.

A prime `p ∣ A^3 X^2` divides `A`, which gives `p^3`, or `X`, which gives `p^2`. A prime
`p ∣ B^3 Y^2` either divides `B`, which gives `p^3`, or is coprime to `B` and divides `Y`. In the
second case, `2`-fullness of `B^2 Y` gives `p^2 ∣ Y`, so `p^4 ∣ Y^2`.
-/

namespace OMA.Proof_Erdos366_erdos_366_R3_H1

theorem main_proof : OMA.R_Erdos366_erdos_366_R3.H1 := by
  intro A B X Y _ _ _ _ hfull
  constructor
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h | h
    · have h3 : p ^ 3 ∣ A ^ 3 := pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow h) 3
      exact (pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans (h3.trans (dvd_mul_right _ _))
    · have h2 : p ^ 2 ∣ X ^ 2 := pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow h) 2
      exact h2.trans (dvd_mul_left _ _)
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hne := (Nat.mem_primeFactors.mp hp).2.2
    by_cases hpB : p ∣ B
    · exact (pow_dvd_pow_of_dvd hpB 3).trans (dvd_mul_right _ _)
    · have hpY : p ∣ Y := by
        rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h | h
        · exact absurd (hpp.dvd_of_dvd_pow h) hpB
        · exact hpp.dvd_of_dvd_pow h
      have hBY : B ^ 2 * Y ≠ 0 := by
        intro h0
        apply hne
        rcases mul_eq_zero.mp h0 with h | h
        · rw [pow_eq_zero_iff (by norm_num)] at h; simp [h]
        · simp [h]
      have h2 := hfull p (Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_right hpY _, hBY⟩)
      have hcop : Nat.Coprime (p ^ 2) (B ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpB)
      have hY2 : p ^ 2 ∣ Y := hcop.dvd_of_dvd_mul_left h2
      have h4 : p ^ 4 ∣ Y ^ 2 := by
        have := pow_dvd_pow_of_dvd hY2 2
        rwa [← pow_mul] at this
      exact (pow_dvd_pow p (by norm_num : 3 ≤ 4)).trans (h4.trans (dvd_mul_left _ _))

end OMA.Proof_Erdos366_erdos_366_R3_H1

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R3.H1 := OMA.Proof_Erdos366_erdos_366_R3_H1.main_proof
