import Flows
namespace Ryser13.Replay
open Orbit Check13 Finset

def rectPart (m : Weights) (s : ℕ) (h : Masks) :=
  ((picks h 0 6).map fun (t,z,n) =>
    (n : ℤ)*(w m "rect" [t,s,z] - w m "rect" [s,t,z])).sum

def fixed (m : Weights) (s : ℕ) (h : Masks) :=
  rectPart m s h - (if s == 4 then (h[4]! : ℤ)*w m "star" h else 0)

theorem fixed_eq (m : Weights) (s : ℕ) (h : Masks) :
    potential m s h = fixed m s h + src m s h + dst m s h := by
  unfold potential fixed src dst rectPart
  let f := fun j : ℕ => (4-(j : ℤ))*w m "edge" (s::h ++ [j])
  let g := fun j : ℕ => (j : ℤ)*w m "back" (s::h ++ [j])
  have e := dot_add h f g
  unfold dot f g at *
  dsimp only
  rw [e]
  ring

def markedPart (m : Weights) (s : ℕ) (h x : Masks) : ℤ :=
  let out := h.zipWith (· - ·) (x ++ [0])
  let outside := picks out 0 6
  (x.zipIdx.map fun (a,j) =>
    if a == 0 then 0 else
    (a : ℤ) * ((picks (x.set j (a-1)) 0 3).map fun (q,u,y) =>
      (y : ℤ) * (outside.map fun (b,v,z) =>
        if q+b > 6 then 0 else
        (z : ℤ) * (w m "mark" [q+b,q,s,j,1,u+v] - w m "mark" [s,j,q+b,q,1,u+v])).sum).sum).sum

def moving (m : Weights) (s : ℕ) (h x : Masks) :=
  markedPart m s h x - w m "prof" (s::x)
    + (if s < 5 then w m "shape" (s::(h++x)) else 0)
    - (if s == 3 then (x[3]! : ℤ)*w m "starback" (h++x) else 0)

theorem dot_zero (x : Masks) : dot x (fun _ => 0) = 0 := by
  simp [dot]

theorem step_eq (m : Weights) (s : ℕ) (hs : s ≤ 6) (h x : Masks) :
    step m s h x = moving m s h x - dep m s h x +
    (if s = 6 then mirror m h x else -arr m (s+1) (enlarged h x) x) := by
  let f := fun j => w m "edge" (s :: h ++ [j])
  let g := fun j => if s < 6 then w m "back" ((s+1)::enlarged h x ++ [j+1]) else 0
  have e := dot_add x f g
  unfold step moving dep arr mirror markedPart
  dsimp only
  unfold dot f g enlarged at e
  rw [e]
  have z := dot_zero x
  unfold dot at *
  unfold enlarged
  by_cases q : s = 6
  · simp only [q,beq_self_eq_true,if_true,lt_self_iff_false,if_false,z]
    ring
  · have t : s < 6 := by omega
    simp only [beq_iff_eq,t,q,if_false,if_true]
    ring

def incomingSum (m : Weights) (A : Mat) (t : ℕ) :=
  ∑ U ∈ sets t, dst m t (H A (flags U))

def localSum (m : Weights) (A : Mat) (s : ℕ) :=
  ∑ S ∈ sets s, (fixed m s (H A (flags S)) +
    ∑ b ∈ univ \ S, moving m s (H A (flags S)) (X A S b))

theorem local_eq {A : Mat} (ha : Lambda A 4) (m : Weights) (s : ℕ) (hs : s ≤ 6) :
    (∑ S ∈ sets s, potential m s (H A (flags S))) + tsum m A s =
      localSum m A s + incomingSum m A s -
        (if s = 6 then 0 else incomingSum m A (s+1)) := by
  have d : (∑ S ∈ sets s, ∑ b ∈ univ \ S, dep m s (H A (flags S)) (X A S b)) =
      ∑ S ∈ sets s, src m s (H A (flags S)) :=
    sum_congr rfl fun S hS => departures ha S m hS
  change _ + (∑ S ∈ sets s, ∑ b ∈ univ \ S, step m s (H A (flags S)) (X A S b)) = _
  simp only [fixed_eq,step_eq m s hs,localSum,incomingSum,sum_add_distrib,sum_sub_distrib,d]
  by_cases q : s = 6
  · subst s
    simp only [if_true,sym_zero ha m]
    ring
  · simp only [q,if_false,sum_neg_distrib,arrivals ha m s]
    ring

theorem dst_zero (A : Mat) : incomingSum cert A 0 = 0 := by
  apply sum_eq_zero
  intro S hS
  have : S = ∅ := card_eq_zero.mp ((in_sets _ _).mp hS)
  subst S
  have hh : H A (flags ∅) = [13,0,0,0,0] := by
    have five : List.range 5 = [0,1,2,3,4] := rfl
    simp [H,hist,degree,five,I]
  rw [hh]
  simp [dst,dot,List.zipIdx_cons]

noncomputable def rest (A : Mat) :=
  (∑ s ∈ range 7, localSum cert A s) + (∑ j ∈ range 5, fsum cert A (j+1)) + psum cert A

theorem telescope (f g : ℕ → ℤ) (h : g 0 = 0) :
    (∑ s ∈ range 7, (f s + g s - if s = 6 then 0 else g (s+1))) = ∑ s ∈ range 7, f s := by
  simp [sum_range_succ,h]
  ring

theorem net_eq {A : Mat} (ha : Lambda A 4) : net A = rest A := by
  unfold net rest
  refine congrArg (fun x : ℤ => x + (∑ j ∈ range 5, fsum cert A (j+1)) + psum cert A) ?_
  trans ∑ s ∈ range 7, (localSum cert A s + incomingSum cert A s -
        (if s = 6 then 0 else incomingSum cert A (s+1)))
  · exact sum_congr rfl fun s hs => local_eq ha cert s (Nat.le_of_lt_succ (mem_range.mp hs))
  · exact telescope _ _ (dst_zero A)

end Ryser13.Replay
#print axioms Ryser13.Replay.net_eq
