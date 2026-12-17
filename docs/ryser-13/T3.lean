import Combine
import TPart0
import TPart1
import TPart2
import TPart3
import TPart4
import TPart5
import TPart6
import TPart7
import TPart8
import TPart9
import TPart10
import TPart11
namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
combineEntries 0 through 248
theorem t3 : ((transitions 3).map (fun p => step cert 3 p.1 p.2)).min? = some (tf 3) :=
  t3_of_before upto249
end Ryser13.Replay
#print axioms Ryser13.Replay.t3
