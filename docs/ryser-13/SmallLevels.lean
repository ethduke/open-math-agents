import Orbit
namespace Ryser13.Orbit
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem level_one : (level 1).length = 1 := by decide +kernel
theorem level_two : (level 2).length = 5 := by decide +kernel
theorem level_three : (level 3).length = 30 := by decide +kernel
end Ryser13.Orbit
#print axioms Ryser13.Orbit.level_three
