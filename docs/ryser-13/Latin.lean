import Cancellation
import Mathlib.Algebra.Group.Fin.Basic
namespace Ryser13.Geometry
abbrev K := Fin 3
abbrev L := Fin 4
abbrev Square := K → K → K
structure Latin (f : Square) : Prop where
  row : ∀ a, Function.Injective (f a)
  col : ∀ b, Function.Injective (fun a => f a b)
def Orthogonal (f g : Square) :=
  ∀ a b c d, f a b = f c d → g a b = g c d → a = c ∧ b = d

def plus (x y : K) : K := x+y
def minus (x y : K) : K := y-x

theorem reduced (f : Square) (h : Latin f) (r : ∀ j, f 0 j = j)
    (c : ∀ i, f i 0 = i) : f = plus := by
  have a := h.row 1
  have b := h.row 2
  have d := h.col 1
  have e := h.col 2
  have u : f 1 1 = 2 ∧ f 1 2 = 0 ∧ f 2 1 = 0 ∧ f 2 2 = 1 := by
    have neq {v : K → K} (hv : Function.Injective v) :
        v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2 :=
      ⟨hv.ne (by decide),hv.ne (by decide),hv.ne (by decide)⟩
    have h1 := neq a
    have h2 := neq b
    have h3 := neq d
    have h4 := neq e
    simp only [c,r] at h1 h2 h3 h4
    have test : ∀ a b c d : K,
        (1 ≠ a ∧ 1 ≠ b ∧ a ≠ b) → (2 ≠ c ∧ 2 ≠ d ∧ c ≠ d) →
        (1 ≠ a ∧ 1 ≠ c ∧ a ≠ c) → (2 ≠ b ∧ 2 ≠ d ∧ b ≠ d) →
        a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by decide +kernel
    exact test _ _ _ _ h1 h2 h3 h4
  funext i j
  fin_cases i <;> fin_cases j <;> first | exact r _ | exact c _ | exact u.1 | exact u.2.1 | exact u.2.2.1 | exact u.2.2.2

theorem reduced_pair (f g : Square) (hf : Latin f) (hg : Latin g) (ho : Orthogonal f g)
    (rf : ∀ j, f 0 j = j) (cf : ∀ i, f i 0 = i) (rg : ∀ j, g 0 j = j) :
    f = plus ∧ g = minus := by
  have p : ∀ i, g i 0 = -i := by
    intro i
    by_cases e : i = 0
    · subst i; exact rg 0
    have q : g i 0 ≠ 0 := fun h => e (hg.col 0 (h.trans (rg 0).symm))
    have s : g i 0 ≠ i := fun h => e (ho i 0 0 i ((cf i).trans (rf i).symm) (h.trans (rg i).symm)).1
    have test : ∀ x y : K, x ≠ 0 → y ≠ 0 → y ≠ x → y = -x := by decide +kernel
    exact test i _ e q s
  have neg : Function.Injective (fun x : K => -x) := fun _ _ e => neg_injective e
  have h : Latin (fun i j => g (-i) j) := ⟨fun i => hg.row _,fun j => (hg.col j).comp neg⟩
  have v := reduced _ h (by simpa) (by simp [p])
  refine ⟨reduced _ hf rf cf,?_⟩
  funext i j
  have q := congrFun (congrFun v (-i)) j
  simpa [minus,plus,sub_eq_add_neg,add_comm] using q

noncomputable def asPerm (v : K → K) (h : Function.Injective v) : Equiv.Perm K :=
  Equiv.ofBijective v (Finite.injective_iff_bijective.mp h)

theorem normalize {f g : Square} (hf : Latin f) (hg : Latin g) (ho : Orthogonal f g) :
    ∃ a c d : Equiv.Perm K, ∀ x y, f (a x) y = c (plus x y) ∧ g (a x) y = d (minus x y) := by
  let c := asPerm (f 0) (hf.row 0)
  let d := asPerm (g 0) (hg.row 0)
  let t := asPerm (fun x => f x 0) (hf.col 0)
  let a := c.trans t.symm
  have z : a 0 = 0 := t.injective (by
    change t (t.symm (c 0)) = t 0
    rw [Equiv.apply_symm_apply]
    rfl)
  let p := fun x y => c.symm (f (a x) y)
  let q := fun x y => d.symm (g (a x) y)
  have hp : Latin p := ⟨fun x => c.symm.injective.comp (hf.row _),
    fun y => c.symm.injective.comp ((hf.col y).comp a.injective)⟩
  have hq : Latin q := ⟨fun x => d.symm.injective.comp (hg.row _),
    fun y => d.symm.injective.comp ((hg.col y).comp a.injective)⟩
  have he : Orthogonal p q := by
    intro x y u v e h
    have r := ho _ _ _ _ (c.symm.injective e) (d.symm.injective h)
    exact ⟨a.injective r.1,r.2⟩
  have e : ∀ j, p 0 j = j := fun j => by unfold p; rw [z]; exact c.symm_apply_apply j
  have h : ∀ i, p i 0 = i := fun i => by
    change c.symm (t (t.symm (c i))) = i
    simp
  have k : ∀ j, q 0 j = j := fun j => by unfold q; rw [z]; exact d.symm_apply_apply j
  obtain ⟨u,v⟩ := reduced_pair _ _ hp hq he e h k
  refine ⟨a,c,d,fun x y => ?_⟩
  rw [← u,← v]
  simp [p,q]
