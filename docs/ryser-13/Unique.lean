import Frame
namespace Ryser13.Geometry
abbrev Lines := Option (L × K)
abbrev Points := L ⊕ (K × K)

def coord (x y : K) : L → K := ![x,y,plus x y,minus x y]
def incident : Lines → Points → Prop
  | none,.inl _ => True
  | none,.inr _ => False
  | some (a,_),.inl b => b = a
  | some (a,i),.inr (x,y) => i = coord x y a

variable {A : Mat} (F : Frame A)

def Frame.rows (e : L → Equiv.Perm K) : Lines → I
  | none => 0
  | some (a,i) => F.r a (e a i)
noncomputable def Frame.cols (e : L → Equiv.Perm K) : Points → I
  | .inl a => F.p a
  | .inr (x,y) => F.cell (e 0 x) y

theorem Frame.bijRows (e : L → Equiv.Perm K) : Function.Bijective (F.rows e) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [Lines,I,L,K]⟩
  rintro (_|⟨a,i⟩) (_|⟨b,j⟩) h
  · rfl
  · exact (F.off _ _ h.symm).elim
  · exact (F.off _ _ h).elim
  · have p : a = b := by by_contra ne; exact F.diff ne _ _ h
    subst b
    rw [show i = j from (e a).injective (F.rinj a h)]

theorem Frame.bijCols (e : L → Equiv.Perm K) : Function.Bijective (F.cols e) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [Points,I,L,K]⟩
  rintro (a|⟨x,y⟩) (b|⟨u,v⟩) h
  · exact congrArg _ (F.pinj h)
  · exact (F.dist _ _ _ h).elim
  · exact (F.dist _ _ _ h.symm).elim
  · have q := F.cell_inj (x := e 0 x) (y := y) (u := e 0 u) (v := v) h
    rw [(e 0).injective q.1,q.2]

theorem coordinates (h : IsDesign A 4 1) :
    ∃ r : Lines ≃ I, ∃ c : Points ≃ I, ∀ l p, A (r l) (c p) = 1 ↔ incident l p := by
  let B := frame h
  obtain ⟨a,c,d,g⟩ := B.standard
  let e : L → Equiv.Perm K := ![a,Equiv.refl _,c,d]
  have norm (j : L) (x y : K) : B.label j (e 0 x) y = e j (coord x y j) := by
    fin_cases j
    · exact (B.at_cell 0 (a x) y).unique (B.lies 0 _ _) (B.meet _ _).1
    · exact (B.at_cell 1 (a x) y).unique (B.lies 1 _ _) (B.meet _ _).2
    · exact (g x y).1
    · exact (g x y).2
  refine ⟨Equiv.ofBijective _ (B.bijRows e), Equiv.ofBijective _ (B.bijCols e),?_⟩
  rintro (_|⟨j,i⟩) (b|⟨x,y⟩)
  · exact iff_true_intro (B.top b)
  · exact iff_false_intro (B.out _ _)
  · exact ⟨fun q => B.only _ _ _ q,fun q => by
      change b = j at q
      subst b
      exact B.pin _ _⟩
  · change A (B.r j (e j i)) (B.cell (e 0 x) y) = 1 ↔ i = coord x y j
    constructor
    · intro q
      apply (e j).injective
      rw [← norm]
      exact (B.at_cell j _ _).unique q (B.lies _ _ _)
    · intro q
      rw [q,← norm]
      exact B.lies _ _ _

def Equivalent (A B : Mat) : Prop :=
  ∃ r c : Equiv.Perm I, ∀ i j, A i j = B (r i) (c j)

theorem unique {B : Mat} (ha : IsDesign A 4 1) (hb : IsDesign B 4 1) : Equivalent A B := by
  obtain ⟨r,c,h⟩ := coordinates ha
  obtain ⟨s,d,k⟩ := coordinates hb
  refine ⟨r.symm.trans s,c.symm.trans d,fun i j => ?_⟩
  have q := (h (r.symm i) (c.symm j)).trans (k (r.symm i) (c.symm j)).symm
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at q
  simp only [Equiv.trans_apply]
  rcases ha.1.1 i j with x|x <;> rcases hb.1.1 (s (r.symm i)) (d (c.symm j)) with y|y <;> omega

theorem per_eq {B : Mat} (h : Equivalent A B) : per A = per B := by
  obtain ⟨r,c,h⟩ := h
  let e : Equiv.Perm (Equiv.Perm I) :=
    ⟨fun t => (r.symm.trans t).trans c,fun t => (r.trans t).trans c.symm,
      fun t => by ext; simp,fun t => by ext; simp⟩
  unfold per
  refine Fintype.sum_equiv e _ _ (fun t => Fintype.prod_equiv r _ _ (fun i => ?_))
  simp [e,h]
end Ryser13.Geometry
#print axioms Ryser13.Geometry.unique
#print axioms Ryser13.Geometry.per_eq
