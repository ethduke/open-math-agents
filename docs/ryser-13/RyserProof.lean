import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Fin.Tuple.Basic

/- Definitions copied from statements/minc-ryser-design-minimum-permanent.lean
   by @MechaVanguard. This standalone file does not import its conjecture. -/
namespace Ryser13
open Finset
abbrev I := Fin 13
abbrev Mat := Matrix I I ℕ

def IsZeroOne {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

def per {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin v), ∏ i : Fin v, A i (σ i)

def Lambda {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) (k : ℕ) : Prop :=
  IsZeroOne A ∧ (∀ i : Fin v, ∑ j : Fin v, A i j = k) ∧ (∀ j : Fin v, ∑ i : Fin v, A i j = k)

def IsDesign {v : ℕ} (D : Matrix (Fin v) (Fin v) ℕ) (k l : ℕ) : Prop :=
  Lambda D k ∧ D * D.transpose = (k - l) • (1 : Matrix (Fin v) (Fin v) ℕ) + l • Matrix.of fun _ _ => 1

def sign (b : Bool) : ℤ := if b then -1 else 1

def term (A : Mat) (s : I → Bool) : ℤ :=
  (∏ i, sign (s i)) * ∏ i, ∑ j, (A i j : ℤ) * sign (s j)

private theorem missing (f : I → I) (hf : ¬ Function.Surjective f) :
    (∑ s : I → Bool, (∏ i, sign (s i)) * ∏ i, sign (s (f i))) = 0 := by
  unfold Function.Surjective at hf
  push Not at hf
  obtain ⟨j,hj⟩ := hf
  let flip := fun (s : I → Bool) (i : I) => if i = j then !(s i) else s i
  have twice (s) : flip (flip s) = s := by
    funext i
    by_cases h : i = j <;> simp [flip,h]
  have neg (s) : (∏ i, sign (flip s i)) = -(∏ i, sign (s i)) := by
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i => sign (s i)) (mem_univ j)]
    have h : sign (flip s j) = -sign (s j) := by simp [flip,sign]; cases s j <;> decide
    rw [h, neg_mul]
    congr 2
    apply prod_congr rfl
    intro i hi
    simp [flip,(mem_erase.mp hi).1]
  apply sum_involution (fun s _ => flip s)
  · intro s _
    have e : (fun i => sign (flip s (f i))) = fun i => sign (s (f i)) := by
      funext i
      simp [flip,hj i]
    rw [neg,e,neg_mul,add_neg_cancel]
  · intro s _ _ h
    have e := congrFun h j
    simp [flip] at e
  · intros; exact mem_univ _
  · intros; exact twice _

theorem glynn (A : Mat) :
    (∑ s : I → Bool, term A s) = 8192 * (per A : ℤ) := by
  unfold term per
  simp only [Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  symm
  apply Fintype.sum_of_injective (fun σ : Equiv.Perm I => (σ : I → I))
    (fun _ _ h => Equiv.ext (congrFun h))
  · intro f hf
    have ns : ¬ Function.Surjective f := fun h =>
      hf ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2 ⟨h,rfl⟩),rfl⟩
    simp only [prod_mul_distrib, mul_left_comm (∏ i, sign _) (∏ i, (A i (f i) : ℤ))]
    rw [← mul_sum, missing f ns, mul_zero]
  · intro σ
    have one (s : I → Bool) : (∏ i, sign (s i)) * (∏ i, sign (s (σ i))) = 1 := by
      rw [Equiv.prod_comp σ (fun i => sign (s i)), ← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      cases s i <;> decide
    simp only [prod_mul_distrib, mul_left_comm (∏ i, sign _) (∏ i, (A i (σ i) : ℤ)),one,mul_one]
    simp [I]

-- A cyclic difference set with each nonzero difference occurring once.
def plane : Mat := Matrix.of fun i j =>
  let d := (13 + j.val - i.val) % 13
  if d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 9 then 1 else 0

set_option maxHeartbeats 4000000 in
theorem design : IsDesign plane 4 1 := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold IsZeroOne
    intro i j; unfold plane; simp only [Matrix.of_apply]; split <;> simp
  · decide +kernel
  · decide +kernel
  · apply Matrix.ext
    intro i
    fin_cases i <;> decide +kernel

def tree : (n : ℕ) → ((Fin n → Bool) → ℤ) → ℤ
  | 0, f => f Fin.elim0
  | n+1, f => tree n (fun s => f (Fin.cons true s)) + tree n (fun s => f (Fin.cons false s))

theorem tree_eq (n : ℕ) (f : (Fin n → Bool) → ℤ) : tree n f = ∑ s, f s := by
  induction n with
  | zero =>
    rw [tree, Fintype.sum_unique]
    congr 1
  | succ n ih =>
    rw [tree,ih,ih,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
        Fintype.sum_prod_type,Fintype.sum_bool]
    rfl
def sparse (s : I → Bool) (i : I) : ℤ :=
  sign (s i) + sign (s (i+1)) + sign (s (i+3)) + sign (s (i+9))

theorem sparse_eq (s : I → Bool) (i : I) :
    (∑ j, (plane i j : ℤ) * sign (s j)) = sparse s i := by
  have rep : ∀ i j : I, (plane i j : ℤ) =
      (if i = j then 1 else 0) + (if i+1 = j then 1 else 0) +
      (if i+3 = j then 1 else 0) + (if i+9 = j then 1 else 0) := by
    intro k
    fin_cases k <;> decide +kernel
  simp [rep,add_mul,sum_add_distrib,sparse]

def fastProd : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n+1, f => if f 0 = 0 then 0 else f 0 * fastProd n (fun i => f i.succ)

theorem fastProd_eq (n : ℕ) (f : Fin n → ℤ) : fastProd n f = ∏ i, f i := by
  induction n with
  | zero => simp [fastProd]
  | succ n ih =>
    rw [fastProd, Fin.prod_univ_succ, ih]
    split
    · simp_all
    · rfl

def quick (s : I → Bool) : ℤ :=
  fastProd 13 (fun i => sparse s i * sign (s i))

theorem quick_eq : quick = term plane := by
  funext s
  simp only [quick, fastProd_eq, prod_mul_distrib, term, sparse_eq]
  exact mul_comm _ _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem quick_value : tree 13 quick = 8192 * 3852 := by decide +kernel

def selected (s : I → Bool) := univ.filter (fun j => s j = true)
def degree (A : Mat) (s : I → Bool) (i : I) : ℕ := ∑ j ∈ selected s, A i j
def coeff (A : Mat) (s : I → Bool) : ℤ :=
  (-1 : ℤ) ^ (selected s).card * ∏ i, (2 - (degree A s i : ℤ))

theorem factor {A : Mat} (ha : Lambda A 4) (s : I → Bool) :
    term A s = 8192 * coeff A s := by
  have one (i : I) : (∑ j, (A i j : ℤ) * sign (s j)) = 2 * (2 - (degree A s i : ℤ)) := by
    have r (j : I) : (A i j : ℤ) * sign (s j) = A i j - 2 * (if s j then (A i j : ℤ) else 0) := by
      cases s j <;> simp [sign]; ring
    have t : (∑ j, (A i j : ℤ)) = 4 := by exact_mod_cast ha.2.1 i
    simp only [r,sum_sub_distrib,← mul_sum,t,degree,selected,Nat.cast_sum,sum_filter,apply_ite Nat.cast,Nat.cast_zero]
    ring
  have sg : (∏ i, sign (s i)) = (-1 : ℤ) ^ (selected s).card := by
    rw [← prod_const]
    simp only [selected, prod_filter, sign]
  unfold term coeff
  simp only [one,sg,prod_mul_distrib,prod_const,card_univ, I,Fintype.card_fin]
  ring

def flipAll (s : I → Bool) := fun i => !(s i)

theorem flip_term (A : Mat) (s : I → Bool) : term A (flipAll s) = term A s := by
  have h (i : I) : sign (flipAll s i) = - sign (s i) := by
    unfold flipAll
    cases s i <;> decide
  simp only [term,h,mul_neg,sum_neg_distrib,prod_neg,card_univ,I,Fintype.card_fin]
  ring

theorem small_sum {A : Mat} (ha : Lambda A 4) :
    (∑ s : I → Bool with (selected s).card ≤ 6, 2 * coeff A s) = (per A : ℤ) := by
  have sz (s : I → Bool) : (selected (flipAll s)).card + (selected s).card = 13 := by
    have h : selected (flipAll s) = univ \ selected s := by
      ext i
      simp [selected,flipAll]
    rw [h,card_sdiff_add_card_eq_card (subset_univ _)]
    simp [I]
  have inv (s) : flipAll (flipAll s) = s := by funext i; simp [flipAll]
  have pair : (∑ s : I → Bool with (selected s).card ≤ 6, term A s) =
      ∑ s : I → Bool with ¬ (selected s).card ≤ 6, term A s := by
    apply sum_bij' (fun s _ => flipAll s) (fun s _ => flipAll s)
    · intro s hs
      simp only [mem_filter,mem_univ,true_and] at hs ⊢
      have := sz s
      omega
    · intro s hs
      simp only [mem_filter,mem_univ,true_and] at hs ⊢
      have := sz s
      omega
    · intros; exact inv _
    · intros; exact inv _
    · intros; exact (flip_term _ _).symm
  have e := glynn A
  rw [← sum_filter_add_sum_filter_not univ (fun s => (selected s).card ≤ 6), ← pair] at e
  simp_rw [factor ha, ← mul_sum] at e
  rw [← mul_sum]
  omega
set_option maxRecDepth 16384

/- Counting lemmas before grouping by symmetry. Using arbitrary test functions
   lets a single bijection handle all choices of weights. -/
abbrev Sub := Finset I
def sets (k : ℕ) : Finset Sub := powersetCard k univ
@[simp] theorem in_sets (S : Sub) (k : ℕ) : S ∈ sets k ↔ S.card = k := by
  simp [sets]

theorem total (k : ℕ) : (sets k).card = Nat.choose 13 k := by
  simp [sets, I]

theorem transition_total (k : ℕ) :
    (∑ S ∈ sets k, (univ \ S).card) = (Nat.choose 13 k) * (13-k) := by
  calc
    _ = ∑ _S ∈ sets k, (13-k) := by
      apply sum_congr rfl
      intro S hs
      rw [card_sdiff_of_subset (subset_univ _), (in_sets S k).mp hs]
      simp [I]
    _ = _ := by simp [total]

theorem deletion (k : ℕ) (w : Sub → I → ℤ) :
    (∑ S ∈ sets k, ∑ b ∈ univ \ S, w S b) =
      ∑ U ∈ sets (k+1), ∑ b ∈ U, w (U.erase b) b := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩) (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,b⟩ hp
    simp at hp ⊢
    simp [card_insert_of_notMem hp.2,hp.1]
  · rintro ⟨U,b⟩ hp
    simp at hp ⊢
    simp [card_erase_of_mem hp.2,hp.1]
  · rintro ⟨S,b⟩ hp
    simp at hp
    simp [hp.2]
  · rintro ⟨U,b⟩ hp
    simp at hp
    simp [insert_erase hp.2]
  · rintro ⟨S,b⟩ hp
    simp at hp
    simp [hp.2]

def opposite (S : Sub) (b : I) := univ \ insert b S

theorem middle (w : Sub → I → ℤ) :
    (∑ S ∈ sets 6, ∑ b ∈ univ \ S, w S b) =
      ∑ S ∈ sets 6, ∑ b ∈ univ \ S, w (opposite S b) b := by
  have inv (S : Sub) (b : I) (hb : b ∉ S) : opposite (opposite S b) b = S := by
    ext j
    by_cases h : j = b <;> simp [opposite,h,hb]
  have ok (S : Sub) (b : I) (hs : S.card = 6) (hb : b ∉ S) :
      (opposite S b).card = 6 ∧ b ∉ opposite S b := by
    simp [opposite,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem hb,hs,I]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨opposite p.1 p.2,p.2⟩) (fun p _ => ⟨opposite p.1 p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,b⟩ hp; simp at hp ⊢; exact ok S b hp.1 hp.2
  · rintro ⟨S,b⟩ hp; simp at hp ⊢; exact ok S b hp.1 hp.2
  · rintro ⟨S,b⟩ hp; simp at hp; simp [inv S b hp.2]
  · rintro ⟨S,b⟩ hp; simp at hp; simp [inv S b hp.2]
  · rintro ⟨S,b⟩ hp; simp at hp; simp [inv S b hp.2]

theorem weighted_edges {A : Mat} (ha : Lambda A 4) (S : Sub) (w : I → ℤ) :
    (∑ b ∈ univ \ S, ∑ i, (A i b : ℤ) * w i) =
      ∑ i, (4 - ∑ j ∈ S, (A i j : ℤ)) * w i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,sum_sdiff_eq_sub (subset_univ _)]
  have hi : (∑ j, (A i j : ℤ)) = 4 := by exact_mod_cast ha.2.1 i
  rw [hi]

theorem weighted_back (A : Mat) (S : Sub) (w : I → ℤ) :
    (∑ b ∈ S, ∑ i, (A i b : ℤ) * w i) =
      ∑ i, (∑ j ∈ S, (A i j : ℤ)) * w i := by
  simp_rw [sum_mul]
  rw [sum_comm]

def hist (A : Mat) (s : I → Bool) (j : ℕ) : ℕ :=
  (univ.filter fun i => degree A s i = j).card

theorem hist_coeff {A : Mat} (ha : Lambda A 4) (s : I → Bool) :
    coeff A s = (-1 : ℤ) ^ (selected s).card *
      ∏ j ∈ range 5, (2 - (j : ℤ)) ^ hist A s j := by
  have h (i : I) (_ : i ∈ univ) : degree A s i ∈ range 5 := by
    rw [mem_range]
    have le : degree A s i ≤ ∑ j, A i j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [ha.2.1 i] at le
    omega
  unfold coeff
  congr 1
  rw [← prod_fiberwise_of_maps_to h]
  apply prod_congr rfl
  intro j _
  unfold hist
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem per_transpose (A : Mat) : per A.transpose = per A := by
  exact (Matrix.permanent_transpose A).symm

def rectangle (A : Mat) (S T : Sub) : ℕ := ∑ i ∈ T, ∑ j ∈ S, A i j

theorem rect_swap (A : Mat) (S T : Sub) :
    rectangle A S T = rectangle A.transpose T S := by
  exact sum_comm (f := fun i j => A i j)

def marked (A : Mat) (k t : ℕ) (w : ℕ → ℕ → ℕ → ℤ) : ℤ :=
  ∑ S ∈ sets k, ∑ T ∈ sets t, ∑ b ∈ univ \ S, ∑ i ∈ univ \ T,
    (A i b : ℤ) * w (∑ j ∈ S, A i j) (∑ a ∈ T, A a b) (rectangle A S T)

theorem marked_swap (A : Mat) (k t : ℕ) (w : ℕ → ℕ → ℕ → ℤ) :
    marked A k t w = marked A.transpose t k (fun q j => w j q) := by
  unfold marked
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro S _
  rw [sum_comm, rect_swap A S T]
  rfl

theorem objective {A : Mat} (ha : Lambda A 4) :
    (∑ s : I → Bool with (selected s).card ≤ 6,
      2 * ((-1 : ℤ) ^ (selected s).card *
        ∏ j ∈ range 5, (2 - (j : ℤ)) ^ hist A s j)) = (per A : ℤ) := by
  simp_rw [← hist_coeff ha]
  exact small_sum ha

def overlap (A : Mat) (i j : I) : ℕ := ∑ a, A i a * A j a

-- Choose the two distinct rows in increasing order, then two common columns.
def cycles (A : Mat) : ℕ :=
  ∑ i, ∑ j : I with i < j, (overlap A i j).choose 2

theorem overlap_self {A : Mat} (ha : Lambda A 4) (i : I) : overlap A i i = 4 := by
  rw [← ha.2.1 i]
  apply sum_congr rfl
  intro a _
  rcases ha.1 i a with h|h <;> simp [h]

theorem overlap_rest {A : Mat} (ha : Lambda A 4) (i : I) :
    ∑ j ∈ univ.erase i, overlap A i j = 12 := by
  have h : ∑ j, overlap A i j = 16 := by
    unfold overlap
    rw [sum_comm]
    simp_rw [← mul_sum,ha.2.2,← sum_mul,ha.2.1]
    rfl
  have t := sum_erase_add univ (overlap A i) (mem_univ i)
  rw [h,overlap_self ha] at t
  omega

theorem design_iff {A : Mat} (ha : Lambda A 4) : IsDesign A 4 1 ↔ cycles A = 0 := by
  have z : cycles A = 0 ↔ ∀ i j : I, i < j → overlap A i j < 2 := by
    simp [cycles,Nat.choose_eq_zero_iff]
  rw [z]
  constructor
  · intro hd i j hij
    have h := congrArg (fun M : Mat => M i j) hd.2
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul] at h
    simp [Matrix.mul_apply, ne_of_lt hij] at h
    unfold overlap
    omega
  · intro h
    have bound (i j : I) (hne : j ≠ i) : overlap A i j ≤ 1 := by
      rcases lt_or_gt_of_ne hne with q|q
      · have t := h j i q
        have sym : overlap A i j = overlap A j i := by
          unfold overlap
          apply sum_congr rfl
          intro a _
          exact Nat.mul_comm _ _
        omega
      · exact Nat.le_of_lt_succ (h i j q)
    refine ⟨ha, Matrix.ext fun i j => ?_⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    by_cases e : i = j
    · subst j
      have t := overlap_self ha i
      simpa [Matrix.mul_apply,overlap] using t
    · have eq : (∑ b ∈ univ.erase i, overlap A i b) =
          ∑ _b ∈ univ.erase i, (1 : ℕ) := by
        rw [overlap_rest ha]
        simp
      have t := (sum_eq_sum_iff_of_le (fun b hb => bound i b (mem_erase.mp hb).1)).mp eq j
        (mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩)
      simpa [Matrix.mul_apply,Matrix.one_apply,e,overlap] using t

-- The verifier reports one minimum for each of twenty families.
-- Use twice the averaged variables, so that no rationals are needed.
abbrev GroupId := Fin 20
def mass : GroupId → ℤ :=
  ![1,13,78,286,715,1287,1716,13,156,858,2860,6435,10296,12012,13,78,286,715,1287,13]
def floorR : GroupId → ℤ :=
  ![0,0,-80,-2582,-1997984,-3897681,-9536963,
    0,-74,-1056154,-2272972,-3039181,-3351740,-413736,
    0,0,-76,-397038,-1685682,-138178]

def scale : ℤ := 10^15
def base : ℤ := 3072000000000000000 + 1287 * 606060606090271
def slope : ℤ := 743921398305055

theorem correction :
    2 * base + ∑ g, (2 * mass g) * floorR g = 2 * 3851999908328625413 := by
  decide +kernel

-- A finite linear certificate. The indices of the equalities and variables
-- are arbitrary, so the reduction is independent of the enumeration order.
structure System (V E : Type) [Fintype V] [Fintype E] where
  family : V → GroupId
  objective : V → ℤ
  entry : E → V → ℤ
  rhs : E → ℤ
  weight : E → ℤ
  count : V → ℤ

namespace System
variable {V E : Type} [Fintype V] [Fintype E] (d : System V E)
def residual (v : V) : ℤ :=
  scale * d.objective v - ∑ e, d.weight e * d.entry e v

structure Valid (A : Mat) : Prop where
  nonneg : ∀ v, 0 ≤ d.count v
  totals : ∀ g, ∑ v with d.family v = g, d.count v = 2 * mass g
  permanent : ∑ v, d.objective v * d.count v = 2 * (per A : ℤ)
  rows : ∀ e, ∑ v, d.entry e v * d.count v = d.rhs e
  constant : ∑ e, d.weight e * d.rhs e = 2 * (base + slope * (cycles A))
  minima : ∀ v, floorR (d.family v) ≤ d.residual v

theorem bound {A : Mat} (h : d.Valid A) :
    3851999908328625413 + 743921398305055 * ((cycles A) : ℤ) ≤
      1000000000000000 * (per A : ℤ) := by
  have lower : (∑ g, (2 * mass g) * floorR g) ≤ ∑ v, d.residual v * d.count v := by
    rw [← sum_fiberwise univ d.family (fun v => d.residual v * d.count v)]
    apply sum_le_sum
    intro g _
    rw [← h.totals g, sum_mul]
    apply sum_le_sum
    intro v hv
    rw [← (mem_filter.mp hv).2, mul_comm (d.count v)]
    exact mul_le_mul_of_nonneg_right (h.minima v) (h.nonneg v)
  have eq : (∑ v, d.residual v * d.count v) =
      scale * (2 * (per A : ℤ)) - 2 * (base + slope * (cycles A)) := by
    simp only [residual, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    rw [← mul_sum, h.permanent, sum_comm]
    simp_rw [← mul_sum,h.rows]
    rw [h.constant]
  rw [eq] at lower
  have c := correction
  unfold scale slope at lower
  omega
end System

theorem plane_per : per plane = 3852 := by
  have h := quick_value
  rw [quick_eq, tree_eq, glynn] at h
  omega

theorem minimum_of_certificate {A : Mat} {V E : Type} [Fintype V] [Fintype E]
    (d : System V E) (h : d.Valid A) : per plane ≤ per A := by
  have := d.bound h
  rw [plane_per]
  omega

theorem gap_of_certificate {A : Mat} {V E : Type} [Fintype V] [Fintype E]
    (d : System V E) (h : d.Valid A) (pos : 0 < (cycles A)) :
    50 * 3852 + 37 * (cycles A) < 50 * per A := by
  have := d.bound h
  omega

theorem minimizer_is_design {A : Mat} {V E : Type} [Fintype V] [Fintype E]
    (ha : Lambda A 4) (d : System V E) (h : d.Valid A) (hle : per A ≤ per plane) :
    IsDesign A 4 1 := by
  rw [design_iff ha]
  rw [plane_per] at hle
  by_contra hn
  have := gap_of_certificate d h (Nat.pos_of_ne_zero hn)
  omega

-- The remaining hypothesis requires the actual local counting system.
theorem ryser_of_certificate {V E : Type} [Fintype V] [Fintype E]
    (sys : Mat → System V E) (valid : ∀ A, Lambda A 4 → (sys A).Valid A) :
    ∃ D : Mat, IsDesign D 4 1 ∧ ∀ A : Mat, Lambda A 4 → per D ≤ per A :=
  ⟨plane, design, fun A ha => minimum_of_certificate (sys A) (valid A ha)⟩

end Ryser13
#print axioms Ryser13.plane_per
#print axioms Ryser13.small_sum
#print axioms Ryser13.ryser_of_certificate
#print axioms Ryser13.objective
#print axioms Ryser13.design_iff
#print axioms Ryser13.minimizer_is_design
