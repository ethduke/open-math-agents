import RectCancel
namespace Ryser13.Replay
open Orbit Check13

def imageTest (k : ℕ) :=
  (List.range k).permutations'.all fun p =>
    (List.range (2^k)).all fun x =>
      image p x < 2^k && (List.range k).all fun j => bit (image p x) j == bit x p[j]!

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem images : (List.range 6).all imageTest = true := by decide +kernel
