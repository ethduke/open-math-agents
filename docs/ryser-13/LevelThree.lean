import Literal
import TestMin
namespace Ryser13.Replay
open Orbit Check13 Lean
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
elab "threeRows" : term => return Lean.toExpr (level 3)
def rows3 : List Masks := threeRows
theorem rows3_correct : level 3 = rows3 := by decide +kernel
theorem shape3 : ((level 3).map (shape cert 3)).min? = some (ff 3) := by
  rw [rows3_correct]
  decide +kernel
end Ryser13.Replay
#print axioms Ryser13.Replay.shape3
