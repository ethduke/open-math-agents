import TestMin
open Ryser13.Replay
-- Run from the directory containing weights.json.
-- Execution is a diagnostic. It does not add a theorem to the environment.
#eval show IO Unit from do
  let m ← IO.ofExcept (Check13.read (← IO.FS.readFile "weights.json"))
  unless minimaTest m do throw (IO.userError "residual mismatch")
  IO.println "minimaTest returned true"
