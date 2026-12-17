import Unique
namespace Ryser13.Replay
open Geometry
variable {A : Mat} (ok : Minima cert) (ha : Lambda A 4)

include ok ha in
theorem sharp_of_checks :
    50 * per A ≥ 50 * 3852 + 37 * cycles A ∧
    (50 * per A = 50 * 3852 + 37 * cycles A ↔ Equivalent A plane) := by
  have e := certified ok ha (cancellation A ha)
  have g : Equivalent A plane → per A = 3852 := fun h => (per_eq h).trans plane_per
  by_cases z : cycles A = 0
  · have q := Geometry.unique ((design_iff ha).mpr z) design
    exact ⟨by rw [g q,z],iff_of_true (by rw [g q,z]) q⟩
  · have h : 50 * per A > 50 * 3852 + 37 * cycles A := by omega
    exact ⟨h.le,⟨fun q => (h.ne' q).elim,fun q => by have := g q; omega⟩⟩

include ok ha in
theorem threshold :
    3852 ≤ per A ∧ (per A = 3852 ↔ IsDesign A 4 1) := by
  have h := (sharp_of_checks ok ha).1
  refine ⟨by omega,fun q => (design_iff ha).mpr (by omega),fun hd => ?_⟩
  exact (per_eq (Geometry.unique hd design)).trans plane_per
end Ryser13.Replay
#print axioms Ryser13.Replay.sharp_of_checks
#print axioms Ryser13.Replay.threshold
