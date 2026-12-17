import Std
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Ryser13.Orbit

abbrev Masks := List Nat

def bit (x i : Nat) : Nat := (x >>> i) % 2
def pop (x : Nat) := ((List.range 5).map (bit x)).sum

-- Both branches are intentional, even for equal masks.
def grow (b : Nat) : Masks → Nat → List Masks
  | [], n => if n = 0 then [[]] else []
  | a :: r, n =>
    if n = 0 then [a :: r] else
    (grow b r n).map (a :: ·) ++
    if pop a < 4 then (grow b r (n-1)).map ((a+b) :: ·) else []

def image (p : List Nat) (x : Nat) : Nat :=
  (p.zipIdx.map fun (i,j) => bit x i * 2^j).sum

def tables (k : Nat) : List (Array Nat) :=
  (List.range k).permutations'.map fun p => ((List.range (2^k)).map (image p)).toArray

def transform (t : Array Nat) (r : Masks) := (r.map (fun x => t[x]?.getD 0)).insertionSort (· ≤ ·)

def best (ts : List (Array Nat)) (r : Masks) : Masks :=
  ts.foldl (fun a p => let z := transform p r; if z.lex a then z else a) (r.insertionSort (· ≤ ·))

def label (ts : List (Array Nat)) (r : Masks) : Masks × Array Nat :=
  let key := best ts r
  let ties := ts.filter (fun t => transform t r == key)
  (key, ((List.range (ts.headD #[]).size).map fun x =>
    ties.foldl (fun m t => min m (t[x]?.getD 0)) 32).toArray)

def candidates (k : Nat) (parents : List Masks) : List Masks :=
  parents.flatMap fun r => ((grow (2^k) r 4).map (fun z => z.insertionSort (· ≤ ·))).eraseDups

def reduce (k : Nat) (cs : List Masks) : List Masks :=
  let ts := tables k
  (Std.TreeSet.ofList (cs.map (best ts))).toList

def level : Nat → List Masks
  | 0 => [List.replicate 13 0]
  | k+1 => reduce (k+1) (candidates k (level k))

def vectors : Masks → Nat → List Masks
  | [], n => if n == 0 then [[]] else []
  | a::r, n => (List.range (min a n + 1)).flatMap fun j =>
    (vectors r (n-j)).map (j :: ·)

def histograms (s : Nat) : List Masks :=
  let caps := (List.range 5).map fun j => if j ≤ s then 13 else 0
  (vectors caps 13).filter fun h => (h.zipIdx.map fun (a,j) => a*j).sum == 4*s

def transitions (s : Nat) : List (Masks × Masks) :=
  (histograms s).flatMap fun h => (vectors (h.take 4) 4).map (h, ·)

end Ryser13.Orbit
