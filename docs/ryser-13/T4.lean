import T4Proof
import LPart0
import LPart1
import LPart2
import LPart3
import LPart4
import LPart5
import LPart6
import LPart7
import LPart8
import LPart9
import LPart10
import LPart11
import LPart12
import LPart13
import LPart14
import LPart15
import LPart16
import LPart17

namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
checkTransitionList
theorem t4 : ((transitions 4).map (fun p => step cert 4 p.1 p.2)).min? = some (tf 4) :=
  finish4 until4_771
end Ryser13.Replay
#print axioms Ryser13.Replay.t4
