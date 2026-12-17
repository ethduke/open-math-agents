import LargeFive
namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 42000
set_option maxHeartbeats 12000000
theorem pairs5_eq : transitions 5 = pairs5 := by decide +kernel
