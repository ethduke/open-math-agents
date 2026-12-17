import T5Proof
import FivePart0
import FivePart1
import FivePart2
import FivePart3
import FivePart4
import FivePart5
import FivePart6
import FivePart7
import FivePart8
import FivePart9
import FivePart10
import FivePart11
import FivePart12
import FivePart13
import FivePart14
import FivePart15
import FivePart16
import FivePart17

namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
checkTransitionFive
theorem t5 : ((transitions 5).map (fun p => step cert 5 p.1 p.2)).min? = some (tf 5) :=
  finish5 until5_1187
end Ryser13.Replay
#print axioms Ryser13.Replay.t5
