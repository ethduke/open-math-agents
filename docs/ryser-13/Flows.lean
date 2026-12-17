import Shift
namespace Ryser13.Replay
open Finset Orbit Check13

def dot (r : Masks) (f : ℕ → ℤ) : ℤ :=
  (r.zipIdx.map (fun (a,j) => (a : ℤ)*f j)).sum

variable {A : Mat} (ha : Lambda A 4) (S : Sub) (b : I) (hb : b ∉ S)

include ha in
theorem dotH (f : ℕ → ℤ) : dot (H A (flags S)) f = ∑ i, f (degree A (flags S) i) := by
  rw [← weighted_hist (flags S) univ 5 f (fun i _ => Nat.lt_succ_of_le (deg_le ha _ i).1)]
  have five : List.range 5 = [0,1,2,3,4] := rfl
  simp only [dot,H,hist,five,List.map_cons,List.map_nil,List.zipIdx_cons,List.zipIdx_nil,
    List.sum_cons,List.sum_nil,sum_range_succ,sum_range_zero,Nat.reduceAdd]
  omega

include ha hb in
theorem dotX (f : ℕ → ℤ) :
    dot (X A S b) f = ∑ i ∈ neighbors A b, f (degree A (flags S) i) := by
  rw [← weighted_hist (flags S) (neighbors A b) 4 f (free ha S b hb)]
  have four' : List.range 4 = [0,1,2,3] := rfl
  simp only [dot,X,incident,four',List.map_cons,List.map_nil,List.zipIdx_cons,List.zipIdx_nil,
    List.sum_cons,List.sum_nil,sum_range_succ,sum_range_zero,Nat.reduceAdd]
  omega

include ha in
theorem onNeighbors (f : I → ℤ) :
    (∑ i ∈ neighbors A b, f i) = ∑ i, (A i b : ℤ) * f i := by
  rw [neighbors,sum_filter]
  exact sum_congr rfl fun i _ => by rcases ha.1 i b with h|h <;> simp [h]

include ha in
theorem outgoing (f : ℕ → ℤ) :
    (∑ b ∈ univ \ S, dot (X A S b) f) =
      dot (H A (flags S)) (fun j => (4-(j : ℤ))*f j) := by
  rw [dotH ha]
  have e := weighted_edges ha S (fun i => f (degree A (flags S) i))
  simp only [degree,sel,Nat.cast_sum] at e ⊢
  rw [← e]
  apply sum_congr rfl
  intro b h
  rw [dotX ha S b (mem_sdiff.mp h).2,onNeighbors ha]
  simp only [degree,sel]

include ha in
theorem incoming (f : ℕ → ℤ) :
    (∑ b ∈ S, dot (X A (S.erase b) b) (fun j => f (j+1))) =
      dot (H A (flags S)) (fun j => (j : ℤ)*f j) := by
  rw [dotH ha]
  have e := weighted_back A S (fun i => f (degree A (flags S) i))
  simp only [degree,sel,Nat.cast_sum] at e ⊢
  rw [← e]
  apply sum_congr rfl
  intro b h
  rw [dotX ha _ b (notMem_erase _ _),← onNeighbors ha]
  apply sum_congr rfl
  intro i hi
  rw [degree,sel,← Nat.add_comm,← show A i b = 1 from (mem_filter.mp hi).2]
  exact congrArg f (add_sum_erase _ _ h)

def dep (m : Weights) (s : ℕ) (h x : Masks) :=
  w m "out" (s::h) + dot x (fun j => w m "edge" (s::h ++ [j]))
def arr (m : Weights) (t : ℕ) (g x : Masks) :=
  w m "in" (t::g) + dot x (fun j => w m "back" (t::g ++ [j+1]))
def src (m : Weights) (s : ℕ) (h : Masks) :=
  (13-(s : ℤ))*w m "out" (s::h) + dot h (fun j => (4-(j : ℤ))*w m "edge" (s::h ++ [j]))
def dst (m : Weights) (t : ℕ) (g : Masks) :=
  (t : ℤ)*w m "in" (t::g) + dot g (fun j => (j : ℤ)*w m "back" (t::g ++ [j]))

include ha in
theorem departures (m : Weights) {s : ℕ} (hs : S ∈ sets s) :
    (∑ b ∈ univ \ S, dep m s (H A (flags S)) (X A S b)) = src m s (H A (flags S)) := by
  have e := card_le_univ S
  have size := (in_sets _ _).mp hs
  rw [size] at e
  unfold dep src
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),size,
    card_univ,Nat.cast_sub e,outgoing ha]
  simp [I]

include ha in
theorem arrivals (m : Weights) (s : ℕ) :
    (∑ S ∈ sets s, ∑ b ∈ univ \ S, arr m (s+1) (enlarged (H A (flags S)) (X A S b)) (X A S b)) =
      ∑ U ∈ sets (s+1), dst m (s+1) (H A (flags U)) := by
  rw [deletion]
  apply sum_congr rfl
  intro U hu
  have e (b : I) (h : b ∈ U) :
      enlarged (H A (flags (U.erase b))) (X A (U.erase b) b) = H A (flags U) := by
    rw [enlarged_eq ha _ _ (notMem_erase _ _),insert_erase h]
  trans ∑ b ∈ U, arr m (s+1) (H A (flags U)) (X A (U.erase b) b)
  · apply sum_congr rfl
    intro b h
    rw [e b h]
  · unfold arr dst
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,(in_sets _ _).mp hu]
    exact congrArg (_ + ·) (incoming ha U (fun j => w m "back" ((s+1)::H A (flags U) ++ [j])))

theorem dot_add (r : Masks) (f g : ℕ → ℤ) :
    dot r (fun j => f j + g j) = dot r f + dot r g := by
  unfold dot
  simp only [mul_add,List.sum_map_add]

end Ryser13.Replay
