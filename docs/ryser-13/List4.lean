import LargeT
namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 45000
set_option maxHeartbeats 12000000
theorem pairs4_eq : transitions 4 = pairs4 := by decide +kernel
