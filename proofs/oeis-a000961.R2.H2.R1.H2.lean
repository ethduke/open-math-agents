import OMAReductions.R_oeis_a000961_R2_H2_R1

/-!
# The mass bound `∏ r ≤ ∏ (r - 1) + ∑_r ∏_{q ≠ r} q`

Step `oeis-a000961.R2.H2.R1.H2`. This is the integer form of the Weierstrass product inequality
`∏ (1 - 1/r) ≥ 1 - ∑ 1/r`, and it holds for every finite set of positive integers. The proof is
an induction on the set. Write `N`, `A` and `S` for the three terms for `T`. Adding `p ∉ T`
turns them into `p N`, `(p - 1) A` and `N + p S`. Then `p N ≤ (p - 1) A + N + p S` follows from
`N ≤ A + S`, `p ≥ 1` and `S ≥ 0`.
-/

namespace OMA.Proof_oeis_a000961_R2_H2_R1_H2

theorem key (T : Finset ℕ) (hT : ∀ r ∈ T, 1 ≤ r) :
    (∏ r ∈ T, (r : ℤ)) ≤ (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hT p (Finset.mem_insert_self p T)
    have ih' := ih (fun r hr => hT r (Finset.mem_insert_of_mem hr))
    have hS : 0 ≤ ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) :=
      Finset.sum_nonneg fun r _ => Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
    have hsum : ∑ r ∈ insert p T, ∏ q ∈ (insert p T).erase r, (q : ℤ) =
        ∏ q ∈ T, (q : ℤ) + p * ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
      rw [Finset.sum_insert hp, Finset.erase_insert hp, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hpr : p ≠ r := by rintro rfl; exact hp hr
      rw [Finset.erase_insert_of_ne hpr,
        Finset.prod_insert (fun h => hp (Finset.mem_of_mem_erase h))]
    rw [Finset.prod_insert hp, Finset.prod_insert hp, hsum]
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hp1)]

theorem main_proof : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ hall
  exact key T fun r hr => (hall r hr).1.one_lt.le

end OMA.Proof_oeis_a000961_R2_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 :=
  OMA.Proof_oeis_a000961_R2_H2_R1_H2.main_proof
