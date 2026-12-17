import LargeSix
namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 42000
set_option maxHeartbeats 12000000
theorem pairs6_eq : transitions 6 = pairs6 := by decide +kernel
