import FourthData
import Parents0
import Parents1
import Parents2
import Parents3
import Parents4
import Parents5

namespace Ryser13.Replay
open Check13 Orbit
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000

theorem expand (rs : List Masks) :
    (candidates 3 rs).map (best (tables 4)) = rs.flatMap block := by
  induction rs with
  | nil => rfl
  | cons r l h =>
    unfold candidates at *
    simp only [List.flatMap_cons,List.map_append,h]
    simp [block,candidates]

noncomputable def combined : List Masks :=
  [data0, data1, data2, data3, data4, data5, data6, data7, data8, data9, data10, data11, data12, data13, data14, data15, data16, data17, data18, data19, data20, data21, data22, data23, data24, data25, data26, data27, data28, data29].flatten

theorem combined_eq : rows3.flatMap block = combined := by
  have e : rows3 = [rows3[0]!, rows3[1]!, rows3[2]!, rows3[3]!, rows3[4]!, rows3[5]!, rows3[6]!, rows3[7]!, rows3[8]!, rows3[9]!, rows3[10]!, rows3[11]!, rows3[12]!, rows3[13]!, rows3[14]!, rows3[15]!, rows3[16]!, rows3[17]!, rows3[18]!, rows3[19]!, rows3[20]!, rows3[21]!, rows3[22]!, rows3[23]!, rows3[24]!, rows3[25]!, rows3[26]!, rows3[27]!, rows3[28]!, rows3[29]!] := by decide +kernel
  conv => lhs; rw [e]
  simp only [List.flatMap_cons,List.flatMap_nil,blockEq0,blockEq1,blockEq2,blockEq3,blockEq4,blockEq5,blockEq6,blockEq7,blockEq8,blockEq9,blockEq10,blockEq11,blockEq12,blockEq13,blockEq14,blockEq15,blockEq16,blockEq17,blockEq18,blockEq19,blockEq20,blockEq21,blockEq22,blockEq23,blockEq24,blockEq25,blockEq26,blockEq27,blockEq28,blockEq29]
  rfl

theorem result : (Std.TreeSet.ofList combined).toList = rows4 := by decide +kernel

theorem bridge (parents mid answer : List Masks) (e : level 3 = parents)
    (h : parents.flatMap block = mid) (t : (Std.TreeSet.ofList mid).toList = answer) :
    level 4 = answer := by
  rw [level.eq_2,e,reduce.eq_def]
  exact (congrArg (fun xs : List Masks => (Std.TreeSet.ofList xs).toList)
      ((expand parents).trans h)).trans t

theorem fourth : level 4 = rows4 := bridge rows3 combined rows4 rows3_correct combined_eq result
end Ryser13.Replay
#print axioms Ryser13.Replay.fourth
