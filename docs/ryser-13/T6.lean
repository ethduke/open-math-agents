import T6Proof
import SixPart0
import SixPart1
import SixPart2
import SixPart3
import SixPart4
import SixPart5
import SixPart6
import SixPart7
import SixPart8
import SixPart9
import SixPart10
import SixPart11
import SixPart12
import SixPart13
import SixPart14
import SixPart15
import SixPart16
import SixPart17

namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
checkTransitionSix
theorem t6 : ((transitions 6).map (fun p => step cert 6 p.1 p.2)).min? = some (tf 6) :=
  finish6 until6_1367
end Ryser13.Replay
#print axioms Ryser13.Replay.t6
