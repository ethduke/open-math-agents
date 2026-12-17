import Orbit
import Lean
open Ryser13.Orbit
namespace Check13

inductive Weights where
  | leaf
  | node (key : List Int) (value : Int) (left right : Weights)
  deriving Lean.ToExpr

def Weights.getD (m : Weights) (k : List Int) (fallback : Int) : Int :=
  match m with
  | .leaf => fallback
  | .node key v l r =>
    match compare k key with
    | .eq => v
    | .lt => l.getD k fallback
    | .gt => r.getD k fallback

def balance : Nat → List (List Int × Int) → Weights
  | 0, _ => .leaf
  | n+1, items =>
    let (l,r) := items.splitAt (items.length / 2)
    match r with
    | [] => .leaf
    | (k,v)::rs => .node k v (balance n l) (balance n rs)

def tagId : String → Int
  | "n" => 1
  | "out" => 2
  | "in" => 3
  | "edge" => 4
  | "back" => 5
  | "prof" => 6
  | "sym" => 7
  | "rect" => 8
  | "mark" => 9
  | "star" => 10
  | "starback" => 11
  | "C" => 12
  | "shape" => 13
  | "extend" => 14
  | _ => 0

def flat (fuel : Nat) : Lean.Json → Except String (List Int)
  | .arr a => do
    let n+1 := fuel | throw "key depth"
    return (← a.toList.mapM (flat n)).flatten
  | .str "t" => pure []
  | n => do return [← n.getInt?]

def read (src : String) : Except String Weights := do
  let mut m : Std.TreeMap (List Int) Int := {}
  for item in ← (← Lean.Json.parse src).getArr? do
    let #[key, v] ← item.getArr? | throw "expected pair"
    let (tag,args) ← match key with
      | .str "C" => pure ("C",[])
      | .arr a => do
        let (.str tag)::tail := a.toList | throw "tag"
        pure (tag,(← tail.mapM (flat 5)).flatten)
      | _ => throw "key"
    if tagId tag == 0 then throw "unknown tag"
    if m.contains (tagId tag :: args) then throw "duplicate"
    m := m.insert (tagId tag :: args) (← v.getInt?)
  if m.size != 4711 then throw "weight count"
  let tree := balance 14 m.toList
  for (k,v) in m.toList do
    if tree.getD k (v+1) != v then throw "tree lookup"
  return tree

def w (m : Weights) (key : String) (l : Masks) := m.getD (tagId key :: l.map Int.ofNat) 0
def histo (n : Nat) (r : Masks) := (List.range n).map (fun j => r.count j)
def smaller (a i : Nat) := a % (2^i) + (a >>> (i+1)) * 2^i
def del (r : Masks) (i : Nat) : Masks × Masks × Masks :=
  let a := r.map (fun x => smaller x i)
  let b := (r.filter (fun x => bit x i == 1)).map (fun x => smaller x i)
  (a,b,histo 5 (a.map pop) ++ histo 4 (b.map pop))

def extend (m : Weights) (key : Masks) (j : Int) :=
  m.getD (tagId "extend" :: key.map Int.ofNat ++ [j]) 0

def pattern (m : Weights) (k : Nat) (tabs prev : List (Array Nat)) (r : Masks) : Int :=
  let plus := if k < 5 then
    let (a,o) := label tabs r
    (13-(k : Int))*extend m a (-1) +
      (r.map (fun x => (4-(pop x : Int))*extend m a (Int.ofNat (o[x]?.getD 0)))).sum
    else 0
  plus - ((List.range k).map fun i =>
    let (a,b,hx) := del r i
    w m "shape" ((k-1)::hx) + if k == 1 then 0 else
      let (q,o) := label prev a
      extend m q (-1) + (b.map (fun x => extend m q (Int.ofNat (o[x]?.getD 0)))).sum).sum

def subsets : Masks → List Masks
  | [] => [[]]
  | x::r => let t := subsets r; t ++ (t.filter (fun s => s.length < 6)).map (x :: ·)

def profile (m : Weights) (r : Masks) : Int :=
  w m "star" (histo 5 (r.map pop)) +
  ((List.range 4).map fun i => w m "starback" (del r i).2.2).sum +
  ((subsets (r.erase 15)).map fun s =>
    let d := (List.range 4).map (fun i => (s.map (fun a => bit a i)).sum)
    w m "prof" (s.length :: histo 4 d)).sum

def check (name : String) (l : List Int) (n : Nat) (v : Int) : IO Unit := do
  IO.println s!"{name} {l.length} {l.min?}"
  if l.length != n || l.min? != some v then throw (IO.userError name)

def shapes (m : Weights) : IO Unit := do
  let mut parents := [List.replicate 13 0]
  for k in [1:6] do
    let ts := tables k
    let prev := tables (k-1)
    let cs := candidates (k-1) parents
    IO.println s!"extensions {k} {cs.length}"
    parents := reduce k cs
    check s!"F{k}" (parents.map (pattern m k ts prev)) (#[1,5,30,326,5421][k-1]!)
      (#[0,0,-76,-397038,-1685682][k-1]!)
    if k == 4 then check "P" ((parents.filter (·.contains 15)).map (profile m)) 93 (-138178)

-- Each choice records (number selected, degree sum, multiplicity).
def picks : Masks → Nat → Nat → List (Nat × Nat × Nat)
  | [], _, _ => [(0,0,1)]
  | a::r, j, limit =>
    (List.range (min a limit + 1)).flatMap fun b =>
      (picks r (j+1) (limit-b)).map fun (c,v,u) => (b+c,j*b+v,a.choose b * u)

def vertex (m : Weights) (s : Nat) (h : Masks) : Int :=
  let key := s :: h
  let c := 2 * (-1 : Int)^s * (h.zipIdx.map fun (a,j) => (2-(j : Int))^a).prod
  let e := (h.zipIdx.map fun (a,j) =>
    (a : Int) * ((4-(j : Int))*w m "edge" (key ++ [j]) + j*w m "back" (key ++ [j]))).sum
  let rect := ((picks h 0 6).map fun (t,z,n) =>
    (n : Int)*(w m "rect" [t,s,z] - w m "rect" [s,t,z])).sum
  10^15*c - w m "n" [s] + (13-(s : Int))*w m "out" key + s*w m "in" key + e + rect
    - (if s == 2 then ((h[2]!.choose 2 : Nat) : Int)*w m "C" [] else 0)
    - (if s == 4 then (h[4]! : Int)*w m "star" h else 0)

def step (m : Weights) (s : Nat) (h x : Masks) : Int :=
  let hx := h ++ x
  let out := h.zipWith (· - ·) (x ++ [0])
  let g := out.zipWith (· + ·) (0 :: x)
  let rev := g.reverse ++ x.reverse
  let sym := w m "sym" (rev ++ hx) - w m "sym" (hx ++ rev)
  let edges := (x.zipIdx.map fun (a,j) =>
    (a : Int) * (w m "edge" (s :: h ++ [j]) + (if s < 6 then w m "back" ((s+1)::g ++ [j+1]) else 0))).sum
  let outside := picks out 0 6
  let marked := (x.zipIdx.map fun (a,j) =>
    if a == 0 then 0 else
    (a : Int) * ((picks (x.set j (a-1)) 0 3).map fun (q,u,y) =>
      (y : Int) * (outside.map fun (b,v,z) =>
        if q+b > 6 then 0 else
        (z : Int) * (w m "mark" [q+b,q,s,j,1,u+v] - w m "mark" [s,j,q+b,q,1,u+v])).sum).sum).sum
  marked - w m "out" (s::h) - w m "prof" (s::x) - edges
    + (if s == 6 then sym else -w m "in" ((s+1)::g))
    + (if s < 5 then w m "shape" (s::hx) else 0)
    - (if s == 3 then (x[3]! : Int)*w m "starback" hx else 0)

def counts (m : Weights) : IO Unit := do
  if w m "n" [0] != 3072000000000000000 || w m "n" [5] != 606060606090271 ||
      w m "C" [] != 743921398305055 then throw (IO.userError "constants")
  for s in [0:7] do
    if s != 0 && s != 5 && w m "n" [s] != 0 then throw (IO.userError "normalization")
    check s!"N{s}" ((histograms s).map (vertex m s)) (#[1,1,5,19,60,85,102][s]!)
      (#[0,0,-80,-2582,-1997984,-3897681,-9536963][s]!)
    check s!"T{s}" ((transitions s).map fun (h,x) => step m s h x) (#[1,5,42,249,771,1187,1367][s]!)
      (#[0,-74,-1056154,-2272972,-3039181,-3351740,-413736][s]!)

end Check13

def main (args : List String) : IO Unit := do
  let m ← IO.ofExcept (Check13.read (← IO.FS.readFile (args.headD "weights.json")))
  Check13.counts m
  Check13.shapes m
