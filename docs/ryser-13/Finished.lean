import F5
import T6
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

theorem all_checks : Minima cert := by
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
      · exact t6
  · intro k hl hk
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|rfl|h
    · exact lowF1
    · exact lowF2
    · exact shape3
    · rcases (show k = 4 ∨ k = 5 by omega) with rfl|rfl
      · exact f4
      · exact f5
  · exact profile_min

theorem ryser_13_4_1 :
    ∃ D : Mat, IsDesign D 4 1 ∧ ∀ A : Mat, Lambda A 4 → per D ≤ per A :=
  minimum all_checks cancellation

theorem sharp_13_4_1 {A : Mat} (ha : Lambda A 4) :
    50 * per A ≥ 50 * 3852 + 37 * cycles A ∧
    (50 * per A = 50 * 3852 + 37 * cycles A ↔ Geometry.Equivalent A plane) :=
  sharp_of_checks all_checks ha

theorem minimum_iff_design {A : Mat} (ha : Lambda A 4) :
    3852 ≤ per A ∧ (per A = 3852 ↔ IsDesign A 4 1) :=
  threshold all_checks ha

theorem minimum_iff_plane {A : Mat} (ha : Lambda A 4) :
    per A = 3852 ↔ Geometry.Equivalent A plane :=
  ⟨fun e => Geometry.unique ((minimum_iff_design ha).2.mp e) design,
   fun h => (Geometry.per_eq h).trans plane_per⟩

end Ryser13.Replay
#print axioms Ryser13.Replay.all_checks
#print axioms Ryser13.Replay.minimum_iff_design
#print axioms Ryser13.Replay.minimum_iff_plane
#print axioms Ryser13.Replay.sharp_13_4_1
#print axioms Ryser13.Replay.ryser_13_4_1
