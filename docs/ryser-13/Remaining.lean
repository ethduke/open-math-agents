import T5
import Sharp
import Cancellation
import T4
import Min4
import Baseline
import T3
import Low
import LevelThree
import UpperN
namespace Ryser13.Replay
open Orbit Check13

-- Every residual inequality in a family is covered by its minimum.
-- These two minima have only been evaluated by the executable.
structure Remaining : Prop where
  T : ((transitions 6).map (fun p => step cert 6 p.1 p.2)).min? = some (tf 6)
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
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s by omega) with rfl|rfl|rfl|rfl|rfl|h
    · exact lowT0
    · exact lowT1
    · exact lowT2
    · exact t3
    · exact t4
    · rcases (show s = 5 ∨ s = 6 by omega) with rfl|rfl
      · exact t5
      · exact rem.T
  · intro k hl hk
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|rfl|h
    · exact lowF1
    · exact lowF2
    · exact shape3
    · rcases (show k = 4 ∨ k = 5 by omega) with rfl|rfl
      · exact f4
      · exact rem.F
  · exact profile_min

theorem conditional_minimum (rem : Remaining) :
    ∃ D : Mat, IsDesign D 4 1 ∧ ∀ A : Mat, Lambda A 4 → per D ≤ per A :=
  minimum (assemble rem) cancellation

theorem conditional_sharp (rem : Remaining) {A : Mat} (ha : Lambda A 4) :
    50 * per A ≥ 50 * 3852 + 37 * cycles A ∧
    (50 * per A = 50 * 3852 + 37 * cycles A ↔ Geometry.Equivalent A plane) :=
  sharp_of_checks (assemble rem) ha
end Ryser13.Replay
#print axioms Ryser13.Replay.conditional_sharp
#print axioms Ryser13.Replay.conditional_minimum
