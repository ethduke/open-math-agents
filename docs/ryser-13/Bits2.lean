import RectCancel
namespace Ryser13.Replay
open Orbit Check13

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem bits_ext {k x y : ℕ} (hk : k ≤ 5) (hx : x < 2^k) (hy : y < 2^k)
    (h : ∀ j < k, bit x j = bit y j) : x = y := by
  have test : (List.range 6).all (fun a => (List.range (2^a)).all fun u =>
      (List.range (2^a)).all fun v =>
        !((List.range a).all fun i => bit u i == bit v i) || u == v) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,
    beq_iff_eq] at test
  rcases test k (by omega) x hx y hy with t|t
  · have u : ((List.range k).all fun i => bit x i == bit y i) = true :=
      List.all_eq_true.mpr fun j hj => beq_iff_eq.mpr (h j (List.mem_range.mp hj))
    simp [u] at t
  · exact t

theorem pop_eq {k x : ℕ} (hk : k ≤ 5) (hx : x < 2^k) :
    pop x = ((List.range k).map (bit x)).sum := by
  have test : (List.range 6).all (fun a => (List.range (2^a)).all fun u =>
    pop u == ((List.range a).map (bit u)).sum) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at test
  exact test k (by omega) x hx

theorem bit_drop {k x j : ℕ} (hk : k ≤ 5) (hx : x < 2^k) (hj : j < k) :
    smaller x j < 2^(k-1) ∧ ∀ i < k-1, bit (smaller x j) i = bit x (if i < j then i else i+1) := by
  have test : (List.range 6).all (fun a => (List.range (2^a)).all fun u =>
    (List.range a).all fun b => smaller u b < 2^(a-1) &&
    (List.range (a-1)).all fun t => bit (smaller u b) t == bit u (if t < b then t else t+1)) = true :=
      by decide +kernel
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at test
  exact test k (by omega) x hx j hj

theorem bit_push {k x z : ℕ} (hk : k < 5) (hx : x < 2^k) (hz : z < 2) :
    bit (x + z*2^k) k = z ∧ ∀ i < k, bit (x + z*2^k) i = bit x i := by
  have test : (List.range 5).all (fun a => (List.range (2^a)).all fun u =>
    (List.range 2).all fun b => bit (u + b*2^a) a == b &&
    (List.range a).all fun t => bit (u + b*2^a) t == bit u t) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq,Bool.and_eq_true] at test
  exact test k hk x hx z hz
