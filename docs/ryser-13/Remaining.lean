import Min4
import Baseline
import T3
import Low
import LevelThree
import UpperN
namespace Ryser13.Replay
open Orbit Check13

-- Every residual inequality in a family is covered by its minimum.
-- These four minima have only been evaluated by the executable.
structure Remaining : Prop where
  T : ∀ s, 4 ≤ s → s ≤ 6 →
    ((transitions s).map (fun p => step cert s p.1 p.2)).min? = some (tf s)
  F : ((level 5).map (shape cert 5)).min? = some (ff 5)

theorem assemble (rem : Remaining) : Minima cert := by
  constructor
  · intro s hs
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact lowN0
    · exact lowN1
    · exact lowN2
    · exact lowN3
    · exact lowN4
    · exact high5
    · exact high6
  · intro s hs
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s by omega) with rfl|rfl|rfl|rfl|h
    · exact lowT0
    · exact lowT1
    · exact lowT2
    · exact t3
    · exact rem.T s h hs
  · intro k hl hk
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|rfl|h
    · exact lowF1
    · exact lowF2
    · exact shape3
    · rcases (show k = 4 ∨ k = 5 by omega) with rfl|rfl
      · exact f4
      · exact rem.F
  · exact profile_min

theorem conditional_minimum (rem : Remaining) (eq : ∀ A, Lambda A 4 → net A + net A.transpose = 0) :
    ∃ D : Mat, IsDesign D 4 1 ∧ ∀ A : Mat, Lambda A 4 → per D ≤ per A :=
  minimum (assemble rem) (fun A ha => balance_of_net ha (eq A ha))
end Ryser13.Replay
#print axioms Ryser13.Replay.conditional_minimum
