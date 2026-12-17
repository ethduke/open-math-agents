import Lemmas
namespace Ryser13.Replay
open Orbit Check13
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
theorem t3_of_before (done : Before 249) :
    ((transitions 3).map (fun p => step cert 3 p.1 p.2)).min? = some (tf 3) := by
  rw [pairs3_correct]
  change (pairs3.map residual3).min? = some _
  rw [List.min?_eq_some_iff]
  constructor
  · exact List.mem_map.mpr ⟨([6,4,1,2,0],[3,0,1,0]),by decide +kernel,by decide +kernel⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    have len : pairs3.length = 249 := by decide +kernel
    have q := done i (by omega)
    simpa only [at3,List.getElem?_eq_getElem hi,Option.getD_some,he] using q
end Ryser13.Replay
