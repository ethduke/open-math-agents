import Literal
import TestMin
namespace Ryser13.Replay
open Orbit Check13 Lean
elab "computedTransitions " n:num : term => return Lean.toExpr (transitions n.getNat)
def pairs3 := computedTransitions 3
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
theorem pairs3_correct : transitions 3 = pairs3 := by decide +kernel

noncomputable def residual3 (p : Masks × Masks) := step cert 3 p.1 p.2
noncomputable def at3 (i : ℕ) := residual3 (pairs3[i]?.getD ([],[]))
