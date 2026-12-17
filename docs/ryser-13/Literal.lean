import Check13

open Lean Check13
namespace Ryser13.Replay
-- The elaborator only supplies a closed witness. Its use proves nothing about it.
elab "fromWeightsFile" : term => do
  let m ← Lean.ofExcept (Check13.read (← IO.FS.readFile "weights.json"))
  return Lean.toExpr m

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000 in
noncomputable def cert : Weights := fromWeightsFile

theorem constants :
    w cert "C" [] = 743921398305055 ∧ w cert "n" [0] = 3072000000000000000 ∧
    w cert "n" [5] = 606060606090271 := by decide +kernel
end Ryser13.Replay
#print axioms Ryser13.Replay.constants
