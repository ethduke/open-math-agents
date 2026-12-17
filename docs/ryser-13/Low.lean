import Literal
import TestMin

namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
theorem lowN0 : ((histograms 0).map (vertex cert 0)).min? = some (nf 0) := by decide +kernel
theorem lowN1 : ((histograms 1).map (vertex cert 1)).min? = some (nf 1) := by decide +kernel
theorem lowN2 : ((histograms 2).map (vertex cert 2)).min? = some (nf 2) := by decide +kernel
theorem lowN3 : ((histograms 3).map (vertex cert 3)).min? = some (nf 3) := by decide +kernel
theorem lowN4 : ((histograms 4).map (vertex cert 4)).min? = some (nf 4) := by decide +kernel
theorem lowT0 : ((transitions 0).map (fun p => step cert 0 p.1 p.2)).min? = some (tf 0) := by decide +kernel
theorem lowT1 : ((transitions 1).map (fun p => step cert 1 p.1 p.2)).min? = some (tf 1) := by decide +kernel
theorem lowT2 : ((transitions 2).map (fun p => step cert 2 p.1 p.2)).min? = some (tf 2) := by decide +kernel
theorem lowF1 : ((level 1).map (shape cert 1)).min? = some (ff 1) := by decide +kernel
theorem lowF2 : ((level 2).map (shape cert 2)).min? = some (ff 2) := by decide +kernel
end Ryser13.Replay
#print axioms Ryser13.Replay.lowT2
