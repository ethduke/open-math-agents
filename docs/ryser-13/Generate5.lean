import Thin
open Ryser13.Orbit
#eval show IO Unit from do
  let xs := level 4
  let ts := (tables 5).toArray
  let mut supports : Std.TreeSet Masks := ∅
  let mut pairs := #[]
  for a in xs do
    let mut line := #[]
    for r in (Ryser13.Replay.thin a 4).map Ryser13.Replay.ordered do
      let t := best ts.toList r
      let some i := ts.findIdx? (fun p => transform p r == t) | throw (IO.userError "missing permutation")
      supports := supports.insert t
      line := line.push (i,t)
    pairs := pairs.push line
  let mut index : Std.TreeMap Masks Nat := ∅
  for r in supports.toList do index := index.insert r index.size
  let rows := supports.toList.map fun r => String.intercalate " " (r.map toString)
  let lines := pairs.toList.map fun line => String.intercalate " " (line.toList.map fun (i,t) => toString (120 * index.getD t 6000 + i))
  IO.println s!"{rows.length}, {lines.length}"
  IO.FS.writeFile "five.txt" (String.intercalate "\n" (rows ++ lines))
