import Residual
namespace Ryser13.Replay
open Orbit Check13

def minimaTest (m : Weights) : Bool :=
  let nt := (List.range 7).all fun s =>
    ((histograms s).map (vertex m s)).min? == some (nf s) &&
    ((transitions s).map (fun p => step m s p.1 p.2)).min? == some (tf s)
  let fs := (List.range 5).all fun j =>
    ((level (j+1)).map (shape m (j+1))).min? == some (ff (j+1))
  nt && fs && (profiles.map (profile m)).min? == some (-138178)

theorem minima_of_test {m : Weights} (h : minimaTest m = true) : Minima m := by
  simp only [minimaTest,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  refine ⟨fun s hs => (h.1.1 s (by omega)).1,fun s hs => (h.1.1 s (by omega)).2,?_,h.2⟩
  intro k h1 h5
  cases k with
  | zero => omega
  | succ j => exact h.1.2 j (by omega)

theorem fromTest {m : Weights} (ok : minimaTest m = true)
    (eq : ∀ A, Lambda A 4 → Balance m A) :
    ∃ D : Mat, IsDesign D 4 1 ∧ ∀ A : Mat, Lambda A 4 → per D ≤ per A :=
  minimum (minima_of_test ok) eq

end Ryser13.Replay
#print axioms Ryser13.Replay.fromTest
