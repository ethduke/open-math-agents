import Latin
namespace Ryser13.Geometry
open Finset Orbit Replay
variable {A : Mat}

theorem dual (h : IsDesign A 4 1) : IsDesign A.transpose 4 1 := by
  have ha := h.1
  have ht : Lambda A.transpose 4 := ⟨fun i j => ha.1 j i,ha.2.2,ha.2.1⟩
  rw [design_iff ht,cycles_transpose ha]
  exact (design_iff ha).mp h

theorem intersect (h : IsDesign A 4 1) {i j : I} (ne : i ≠ j) :
    ∃! p, A i p = 1 ∧ A j p = 1 := by
  have eq := congrArg (fun M : Mat => M i j) h.2
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.of_apply,smul_eq_mul] at eq
  simp [Matrix.mul_apply,ne] at eq
  have c : (univ.filter (fun p => A i p = 1 ∧ A j p = 1)).card = 1 := by
    have hsum := sum_boole (R := ℕ) (fun p => A i p = 1 ∧ A j p = 1) univ
    simp only [Nat.cast_id] at hsum
    rw [← hsum]
    apply Eq.trans _ eq
    apply sum_congr rfl
    intro p _
    rcases h.1.1 i p with a|a <;> rcases h.1.1 j p with b|b <;> simp [a,b]
  obtain ⟨p,hp⟩ := card_eq_one.mp c
  have e (x : I) : A i x = 1 ∧ A j x = 1 ↔ x = p := by
    have t := congrArg (fun s : Sub => x ∈ s) hp
    simpa using t
  exact ⟨p,(e p).mpr rfl,fun x hx => (e x).mp hx⟩

structure Frame (A : Mat) where
  design : IsDesign A 4 1
  p : L → I
  r : L → K → I
  top : ∀ a, A 0 (p a) = 1
  pinj : Function.Injective p
  pin : ∀ a i, A (r a i) (p a) = 1
  off : ∀ a i, r a i ≠ 0
  rinj : ∀ a, Function.Injective (r a)
  onto : ∀ a u, u ≠ 0 → A u (p a) = 1 → ∃ i, r a i = u

noncomputable def frame (h : IsDesign A 4 1) : Frame A := by
  let a := neighbors A.transpose 0
  let e : L ≃ ↥a := (Fintype.equivFinOfCardEq (by simp [a,four (dual h).1])).symm
  let p := fun x => (e x).val
  have top (x) : A 0 (p x) = 1 := (mem_filter.mp (e x).property).2
  let s := fun x => (neighbors A (p x)).erase 0
  have len (x) : Fintype.card ↥(s x) = 3 := by
    have t : 0 ∈ neighbors A (p x) := mem_filter.mpr ⟨mem_univ _,top x⟩
    rw [Fintype.card_coe]
    unfold s
    rw [card_erase_of_mem t,four h.1]
  let f := fun x => (Fintype.equivFinOfCardEq (len x)).symm
  refine ⟨h,p,fun x i => (f x i).val,top,fun _ _ g => e.injective (Subtype.ext g),
    fun x i => (mem_filter.mp (mem_erase.mp (f x i).property).2).2,
    fun x i => (mem_erase.mp (f x i).property).1,
    fun x _ _ g => (f x).injective (Subtype.ext g),?_⟩
  intro x u ne hu
  let z : ↥(s x) := ⟨u,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,hu⟩⟩⟩
  exact ⟨(f x).symm z,by rw [Equiv.apply_symm_apply]⟩

variable (F : Frame A)
theorem Frame.only (a b : L) (i : K) (e : A (F.r a i) (F.p b) = 1) : b = a :=
  F.pinj ((intersect F.design (F.off a i)).unique ⟨e,F.top b⟩ ⟨F.pin a i,F.top a⟩)

theorem Frame.diff {a b : L} (h : a ≠ b) (i j : K) : F.r a i ≠ F.r b j := by
  intro eq
  exact h (F.only b a j (eq ▸ F.pin a i))

theorem Frame.cross (x y : K) : ∃! q, A (F.r 0 x) q = 1 ∧ A (F.r 1 y) q = 1 :=
  intersect F.design (F.diff (by decide) x y)
noncomputable def Frame.cell (x y : K) := (F.cross x y).exists.choose
theorem Frame.meet (x y : K) :
    A (F.r 0 x) (F.cell x y) = 1 ∧ A (F.r 1 y) (F.cell x y) = 1 :=
  (F.cross x y).exists.choose_spec

theorem Frame.out (x y : K) : A 0 (F.cell x y) ≠ 1 := by
  intro e
  have q := (intersect F.design (F.off 0 x)).unique
    (show A (F.r 0 x) (F.cell x y) = 1 ∧ _ from ⟨(F.meet x y).1,e⟩)
    (show A (F.r 0 x) (F.p 0) = 1 ∧ _ from ⟨F.pin 0 x,F.top 0⟩)
  exact (show (0 : L) ≠ 1 by decide) (F.only 1 0 y (q ▸ (F.meet x y).2))

theorem Frame.dist (a : L) (x y : K) : F.p a ≠ F.cell x y :=
  fun e => F.out x y (e ▸ F.top a)

theorem Frame.at_cell (a : L) (x y : K) :
    ∃! i, A (F.r a i) (F.cell x y) = 1 := by
  have h := intersect (dual F.design) (F.dist a x y)
  obtain ⟨u,hu⟩ := h.exists
  obtain ⟨i,rfl⟩ := F.onto a u (fun e => F.out x y (e ▸ hu.2)) hu.1
  refine ⟨i,hu.2,fun j hj => F.rinj a (h.unique ?_ hu)⟩
  exact ⟨F.pin a j,hj⟩

noncomputable def Frame.label (a : L) (x y : K) := (F.at_cell a x y).exists.choose
theorem Frame.lies (a : L) (x y : K) : A (F.r a (F.label a x y)) (F.cell x y) = 1 :=
  (F.at_cell a x y).exists.choose_spec
theorem Frame.cell_inj {x y u v : K} (h : F.cell x y = F.cell u v) : x = u ∧ y = v :=
  ⟨(F.at_cell 0 u v).unique (h ▸ (F.meet x y).1) (F.meet u v).1,
   (F.at_cell 1 u v).unique (h ▸ (F.meet x y).2) (F.meet u v).2⟩
theorem Frame.labels {a b : L} (ne : a ≠ b) : Orthogonal (F.label a) (F.label b) := by
  intro x y u v q t
  apply F.cell_inj
  apply (intersect F.design (F.diff ne (F.label a x y) (F.label b x y))).unique
  · exact ⟨F.lies a x y,F.lies b x y⟩
  · rw [q,t]
    exact ⟨F.lies a u v,F.lies b u v⟩

theorem Frame.lat {a : L} (h : a ≠ 0) (k : a ≠ 1) : Latin (F.label a) := by
  have e (x y) : F.label 0 x y = x := (F.at_cell 0 x y).unique (F.lies 0 x y) (F.meet x y).1
  have g (x y) : F.label 1 x y = y := (F.at_cell 1 x y).unique (F.lies 1 x y) (F.meet x y).2
  exact ⟨fun x y v q => (F.labels h x y x v q (by rw [e,e])).2,
    fun y x u q => (F.labels k x y u y q (by rw [g,g])).1⟩

theorem Frame.standard :
    ∃ a c d : Equiv.Perm K, ∀ x y,
      F.label 2 (a x) y = c (plus x y) ∧ F.label 3 (a x) y = d (minus x y) :=
  normalize (F.lat (by decide) (by decide)) (F.lat (by decide) (by decide)) (F.labels (by decide))
