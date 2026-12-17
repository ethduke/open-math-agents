import Literal
import TestMin
namespace Ryser13.Replay
open Orbit Check13 Lean
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

-- Kernel equality checks pin the elaborator's data to the actual generator.
elab "computedHistograms " n:num : term => return Lean.toExpr (histograms n.getNat)

def h5 : List Masks := computedHistograms 5
theorem h5_correct : histograms 5 = h5 := by decide +kernel

private theorem left5 : (h5.take 50).all (fun r => decide (nf 5 ≤ vertex cert 5 r)) = true :=
  by decide +kernel
private theorem right5 : (h5.drop 50).all (fun r => decide (nf 5 ≤ vertex cert 5 r)) = true :=
  by decide +kernel

theorem high5 : ((histograms 5).map (vertex cert 5)).min? = some (nf 5) := by
  rw [h5_correct,List.min?_eq_some_iff]
  refine ⟨List.mem_map.mpr ⟨[6, 1, 0, 5, 1],by decide +kernel,by decide +kernel⟩,?_⟩
  intro b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  rw [← List.take_append_drop 50 h5,List.mem_append] at hr
  rcases hr with hl|hr
  · exact of_decide_eq_true (List.all_eq_true.mp left5 r hl)
  · exact of_decide_eq_true (List.all_eq_true.mp right5 r hr)

def h6 : List Masks := computedHistograms 6
theorem h6_correct : histograms 6 = h6 := by decide +kernel

private theorem left6 : (h6.take 50).all (fun r => decide (nf 6 ≤ vertex cert 6 r)) = true :=
  by decide +kernel
private theorem right6 : (h6.drop 50).all (fun r => decide (nf 6 ≤ vertex cert 6 r)) = true :=
  by decide +kernel

theorem high6 : ((histograms 6).map (vertex cert 6)).min? = some (nf 6) := by
  rw [h6_correct,List.min?_eq_some_iff]
  refine ⟨List.mem_map.mpr ⟨[5, 2, 0, 2, 4],by decide +kernel,by decide +kernel⟩,?_⟩
  intro b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  rw [← List.take_append_drop 50 h6,List.mem_append] at hr
  rcases hr with hl|hr
  · exact of_decide_eq_true (List.all_eq_true.mp left6 r hl)
  · exact of_decide_eq_true (List.all_eq_true.mp right6 r hr)
end Ryser13.Replay
#print axioms Ryser13.Replay.high6
