import FourthData
namespace Ryser13.Replay
open Orbit Check13 Lean Elab Command

-- Untrusted hints. Each chosen row must satisfy its own inequality, and
-- all children of every parent must be shown to reach checked rows.
def hintLines : IO (Array String) := do
  return (← IO.FS.readFile "five.txt").splitOn "\n" |>.toArray
def readLine5 (s : String) : Masks := (s.splitOn " ").map String.toNat!
elab "hintRows" : term => do
  let l ← hintLines
  return toExpr ((List.range 68).map fun i =>
    (l.extract (80*i) (min 5421 (80*i+80))).toList.map readLine5)
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000
noncomputable def chunks5 : List (List Masks) := hintRows
noncomputable def row5 (i : ℕ) := ((chunks5[i/80]?.getD [])[i%80]?).getD []
noncomputable def check5 (j : ℕ) :=
  (List.range 5).all fun k => let i := 5*j+k; i ≥ 5421 || decide (ff 5 ≤ shape cert 5 (row5 i))
elab "runFifth " a:num " to " b:num : command => do
  for i in [a.getNat:b.getNat+1] do
    let name := mkIdent (.mkSimple s!"cost5_{i}")
    let n := Syntax.mkNumLit (toString i)
    elabCommand (← `(theorem $name : check5 $n = true := by decide +kernel))
