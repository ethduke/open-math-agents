import Merge4
import Assemble4
import Shapes0
import Shapes1
import Shapes2
import Profile0
import Profile1
import Profile2

namespace Ryser13.Replay
open Check13 Orbit
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
joinChecks shapes
joinChecks profiles

theorem f4 : ((level 4).map (shape cert 4)).min? = some (ff 4) := by
  rw [fourth]
  exact boundFourth shapeUntil66

theorem profile_min : (profiles.map (profile cert)).min? = some (-138178) := by
  unfold profiles
  rw [fourth,filtered]
  exact profBound profileUntil93

end Ryser13.Replay
#print axioms Ryser13.Replay.f4
#print axioms Ryser13.Replay.profile_min
