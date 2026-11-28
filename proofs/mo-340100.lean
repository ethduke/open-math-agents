import OMAStatements.S_mo_340100


open OMA.S_mo_340100 Finset

def E1_colg {n : ℕ} (σ : Equiv.Perm (Pos n)) (k : ℕ) : Finset (Pos n) :=
  univ.filter fun q => q.val < k ∧ k ≤ (σ.symm q).val

def E1_rowg {n : ℕ} (σ : Equiv.Perm (Pos n)) (k : ℕ) : Finset (Pos n) :=
  univ.filter fun p => p.val < k ∧ k ≤ (σ p).val

def E1_c1 {n : ℕ} (σ : Equiv.Perm (Pos n)) (k : Pos n) : ℕ :=
  if σ k = k then 0 else if k < σ k then 1
  else ((E1_colg σ k.val).sort.idxOf (σ k)) + 2

def E1_c2 {n : ℕ} (σ : Equiv.Perm (Pos n)) (k : Pos n) : ℕ :=
  if σ.symm k < k then ((E1_rowg σ k.val).sort.idxOf (σ.symm k)) + 2 else 0

theorem E1_gaps_col {n : ℕ} (σ : Equiv.Perm (Pos n)) (B : Board n) (k : ℕ)
    (hB : ∀ p q, B p q = true ↔ p.val < k ∧ q.val < k ∧ σ p = q) :
    gaps B k = E1_colg σ k := by
  ext q
  simp only [gaps, initial, E1_colg, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨hq, ?_⟩
    by_contra hlt
    have hlt' : (σ.symm q).val < k := Nat.lt_of_not_le hlt
    have h1 := h (σ.symm q) hlt'
    have h2 : B (σ.symm q) q = true := (hB _ _).2 ⟨hlt', hq, by simp⟩
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · rintro ⟨hq, h⟩
    refine ⟨hq, ?_⟩
    intro i hi
    by_contra hne
    have h2 : B i q = true := by simpa using hne
    have h3 := ((hB _ _).1 h2).2.2
    have h4 : σ.symm q = i := by rw [← h3]; simp
    rw [h4] at h
    omega

theorem E1_gaps_row {n : ℕ} (σ : Equiv.Perm (Pos n)) (B : Board n) (k : ℕ)
    (hB : ∀ p q, B p q = true ↔ p.val < k ∧ q.val < k ∧ σ p = q) :
    gaps (fun x y => B y x) k = E1_rowg σ k := by
  ext p
  simp only [gaps, initial, E1_rowg, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    by_contra hlt
    have hlt' : (σ p).val < k := Nat.lt_of_not_le hlt
    have h1 := h (σ p) hlt'
    have h2 : B p (σ p) = true := (hB _ _).2 ⟨hp, hlt', rfl⟩
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro i hi
    by_contra hne
    have h2 : B p i = true := by simpa using hne
    have h3 := ((hB _ _).1 h2).2.2
    rw [h3] at h
    omega

theorem E1_inv {n r : ℕ} (σ : Equiv.Perm (Pos n)) (c : Code n r)
    (h1 : ∀ k, (c k).1.val = E1_c1 σ k) (h2 : ∀ k, (c k).2.val = E1_c2 σ k) :
    ∀ (k : ℕ) (p q : Pos n), expose c k p q = true ↔ p.val < k ∧ q.val < k ∧ σ p = q := by
  intro k
  induction k with
  | zero => intro p q; simp [expose]
  | succ k ih =>
    intro p q
    have hc := E1_gaps_col σ (expose c k) k ih
    have hr := E1_gaps_row σ (expose c k) k ih
    simp only [expose]
    split_ifs with ha hb hd
    · obtain ⟨hp, hq⟩ := ha
      have hpq : p = q := Fin.ext (by omega)
      subst hpq
      rw [decide_eq_true_iff, h1 p]
      unfold E1_c1
      constructor
      · intro h
        refine ⟨by omega, by omega, ?_⟩
        by_contra hne
        rw [if_neg hne] at h
        split_ifs at h
      · rintro ⟨-, -, h⟩
        rw [if_pos h]
    · obtain ⟨hp, hq⟩ := hb
      rw [hc]
      unfold rankMatch
      rw [decide_eq_true_iff, h1 p]
      have hpk : (E1_colg σ k) = E1_colg σ p.val := by rw [hp]
      constructor
      · rintro ⟨hm, he⟩
        refine ⟨by omega, by omega, ?_⟩
        have hx : ¬ σ p = p := by intro e; unfold E1_c1 at he; rw [if_pos e] at he; omega
        have hy : ¬ p < σ p := by
          intro e; unfold E1_c1 at he; rw [if_neg hx, if_pos e] at he; omega
        unfold E1_c1 at he
        rw [if_neg hx, if_neg hy, ← hpk] at he
        have he' : (E1_colg σ k).sort.idxOf (σ p) = (E1_colg σ k).sort.idxOf q := by
          omega
        have hm' : q ∈ (E1_colg σ k).sort := (Finset.mem_sort _).2 hm
        exact ((List.idxOf_inj hm').1 he'.symm).symm
      · rintro ⟨-, -, h⟩
        have hlt : (σ p).val < p.val := by rw [h]; omega
        refine ⟨?_, ?_⟩
        · simp only [E1_colg, mem_filter, mem_univ, true_and]
          refine ⟨hq, ?_⟩
          rw [← h]; simp [hp]
        · unfold E1_c1
          have hx : ¬ σ p = p := by intro e; rw [e] at hlt; omega
          have hy : ¬ p < σ p := by intro e; have := Fin.lt_def.1 e; omega
          rw [if_neg hx, if_neg hy, hpk, h]
    · obtain ⟨hq, hp⟩ := hd
      rw [hr]
      unfold rankMatch
      rw [decide_eq_true_iff, h2 q]
      have hqk : (E1_rowg σ k) = E1_rowg σ q.val := by rw [hq]
      constructor
      · rintro ⟨hm, he⟩
        refine ⟨by omega, by omega, ?_⟩
        have hx : σ.symm q < q := by
          by_contra e; unfold E1_c2 at he; rw [if_neg e] at he; omega
        unfold E1_c2 at he
        rw [if_pos hx, ← hqk] at he
        have he' : (E1_rowg σ k).sort.idxOf (σ.symm q) = (E1_rowg σ k).sort.idxOf p := by
          omega
        have hm' : p ∈ (E1_rowg σ k).sort := (Finset.mem_sort _).2 hm
        have := ((List.idxOf_inj hm').1 he'.symm)
        rw [this]; simp
      · rintro ⟨-, -, h⟩
        have hs : σ.symm q = p := by rw [← h]; simp
        refine ⟨?_, ?_⟩
        · simp only [E1_rowg, mem_filter, mem_univ, true_and]
          refine ⟨hp, ?_⟩
          rw [h]; omega
        · unfold E1_c2
          have hx : σ.symm q < q := by rw [hs]; exact Fin.lt_def.2 (by omega)
          rw [if_pos hx, hqk, hs]
    · rw [ih p q]
      constructor
      · rintro ⟨a, b, e⟩; exact ⟨by omega, by omega, e⟩
      · rintro ⟨a, b, e⟩; exact ⟨by omega, by omega, e⟩

theorem E1_nextOn {n : ℕ} (σ : Equiv.Perm (Pos n)) (B : Board n)
    (hB : ∀ p q, B p q = true ↔ σ p = q) (p : Pos n) : nextOn B p = σ p := by
  unfold nextOn
  have h : (univ.filter (fun j => B p j = true)) = {σ p} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hB]
    exact eq_comm
  rw [h, Finset.min_singleton]
  rfl

theorem E1_recover {n r : ℕ} (σ : Equiv.Perm (Pos n)) (c : Code n r)
    (h1 : ∀ k, (c k).1.val = E1_c1 σ k) (h2 : ∀ k, (c k).2.val = E1_c2 σ k)
    (j : Pos n) : recover c j = (σ)^[j.val] 0 := by
  have hB : ∀ p q, expose c (n+1) p q = true ↔ σ p = q := by
    intro p q
    rw [E1_inv σ c h1 h2]
    constructor
    · rintro ⟨-, -, e⟩; exact e
    · intro e; exact ⟨p.2, q.2, e⟩
  have h : nextOn (expose c (n+1)) = σ := funext (E1_nextOn σ _ hB)
  unfold recover
  rw [h]

theorem E1_card_gaps {n : ℕ} (σ : Equiv.Perm (Pos n)) (k : ℕ) :
    (E1_colg σ k).card = (E1_rowg σ k).card := by
  have hc : (E1_colg σ k).card +
      (univ.filter fun q : Pos n => q.val < k ∧ (σ.symm q).val < k).card = (initial n k).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := initial n k)
      (fun q => k ≤ (σ.symm q).val)]
    congr 1
    · congr 1; ext q; simp [E1_colg, initial]
    · congr 1; ext q; simp [initial]
  have hr : (E1_rowg σ k).card +
      (univ.filter fun p : Pos n => p.val < k ∧ (σ p).val < k).card = (initial n k).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := initial n k)
      (fun p => k ≤ (σ p).val)]
    congr 1
    · congr 1; ext q; simp [E1_rowg, initial]
    · congr 1; ext q; simp [initial]
  have he : (univ.filter fun q : Pos n => q.val < k ∧ (σ.symm q).val < k) =
      (univ.filter fun p : Pos n => p.val < k ∧ (σ p).val < k).image σ := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨σ.symm q, ⟨b, by simpa using a⟩, by simp⟩
    · rintro ⟨p, ⟨a, b⟩, rfl⟩
      exact ⟨b, by simpa using a⟩
  rw [he, Finset.card_image_of_injective _ σ.injective] at hc
  omega

theorem E1_rowg_le {n : ℕ} (w : Word n) (hb : Function.Bijective w) (σ : Equiv.Perm (Pos n))
    (hσ : ∀ l, σ (w l) = w (l+1)) (k : ℕ) (hk : k < n+2) :
    (E1_rowg σ k).card ≤ interleaving w := by
  have hS : ∀ i, i ∈ (univ.filter (fun i => w i ∈ arc (0 : Pos n) k)) ↔ (w i).val < k := by
    intro i
    simp [arc, initial]
  have hsub : E1_rowg σ k ⊆
      ((univ.filter (fun i => w i ∈ arc (0 : Pos n) k)).filter
        (fun i => i.val = n ∨ i+1 ∉ (univ.filter (fun i => w i ∈ arc (0 : Pos n) k)))).image w := by
    intro p hp
    obtain ⟨l, rfl⟩ := hb.surjective p
    simp only [E1_rowg, mem_filter, mem_univ, true_and] at hp
    refine mem_image.2 ⟨l, mem_filter.2 ⟨(hS l).2 hp.1, Or.inr ?_⟩, rfl⟩
    rw [hS, ← hσ l]
    omega
  calc (E1_rowg σ k).card ≤ _ := Finset.card_le_card hsub
    _ ≤ runs (univ.filter (fun i => w i ∈ arc (0 : Pos n) k)) := Finset.card_image_le
    _ ≤ (range (n+2)).sup (fun k => runs (univ.filter (fun i => w i ∈ arc (0 : Pos n) k))) :=
      Finset.le_sup (f := fun k => runs (univ.filter (fun i => w i ∈ arc (0 : Pos n) k)))
        (mem_range.2 hk)
    _ ≤ interleaving w :=
      Finset.le_sup (f := fun a : Pos n => (range (n+2)).sup
        fun k => runs (univ.filter (fun i => w i ∈ arc a k))) (mem_univ 0)

theorem E1_iter {n : ℕ} (w : Word n) (h0 : w 0 = 0) (σ : Equiv.Perm (Pos n))
    (hσ : ∀ l, σ (w l) = w (l+1)) :
    ∀ (j : ℕ) (hj : j < n+1), (σ)^[j] 0 = w ⟨j, hj⟩ := by
  intro j
  induction j with
  | zero => intro hj; exact h0.symm
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), hσ]
    congr 1
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hj]

/-- ENC: every eligible word is recovered from a code with bounded ranks. -/
theorem L_enc : ∀ (n r : ℕ) (w : Word n), rooted w → interleaving w ≤ r →
    ∃ c : Code n r, recover c = w := by
  rintro n r w ⟨h0, hb⟩ hr
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Pos n), ∀ l, σ (w l) = w (l+1) := by
    refine ⟨(Equiv.ofBijective w hb).symm.trans
      ((Equiv.addRight 1).trans (Equiv.ofBijective w hb)), ?_⟩
    intro l
    have h : (Equiv.ofBijective w hb).symm (w l) = l :=
      (Equiv.symm_apply_eq _).2 rfl
    simp only [Equiv.trans_apply, h]
    rfl
  have hrow : ∀ k : Pos n, (E1_rowg σ k.val).card ≤ r := fun k =>
    le_trans (E1_rowg_le w hb σ hσ k.val (by omega)) hr
  have b1 : ∀ k : Pos n, E1_c1 σ k < r+2 := by
    intro k
    unfold E1_c1
    by_cases hx : σ k = k
    · rw [if_pos hx]; omega
    · rw [if_neg hx]
      by_cases hy : k < σ k
      · rw [if_pos hy]; omega
      · rw [if_neg hy]
        have hlt : (σ k).val < k.val := by
          have h1 : ¬ k.val < (σ k).val := fun e => hy (Fin.lt_def.2 e)
          have h2 : (σ k).val ≠ k.val := fun e => hx (Fin.ext e)
          omega
        have hm : σ k ∈ (E1_colg σ k.val).sort := by
          rw [Finset.mem_sort]
          simp only [E1_colg, mem_filter, mem_univ, true_and]
          exact ⟨hlt, by simp⟩
        have h3 := List.idxOf_lt_length_of_mem hm
        rw [Finset.length_sort, E1_card_gaps] at h3
        have := hrow k
        omega
  have b2 : ∀ k : Pos n, E1_c2 σ k < r+2 := by
    intro k
    unfold E1_c2
    by_cases hx : σ.symm k < k
    · rw [if_pos hx]
      have hm : σ.symm k ∈ (E1_rowg σ k.val).sort := by
        rw [Finset.mem_sort]
        simp only [E1_rowg, mem_filter, mem_univ, true_and]
        exact ⟨Fin.lt_def.1 hx, by simp⟩
      have h3 := List.idxOf_lt_length_of_mem hm
      rw [Finset.length_sort] at h3
      have := hrow k
      omega
    · rw [if_neg hx]; omega
  refine ⟨fun k => (⟨E1_c1 σ k, b1 k⟩, ⟨E1_c2 σ k, b2 k⟩), ?_⟩
  funext j
  rw [E1_recover σ _ (fun _ => rfl) (fun _ => rfl), E1_iter w h0 σ hσ j.val j.2]

theorem LW_mod_sub (x N : ℕ) (h1 : N ≤ x) (h2 : x < 2 * N) : x % N = x - N := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem LW_val_succ {n : ℕ} (i : Pos n) (h : i.val < n) : (i + 1).val = i.val + 1 := by
  rw [Fin.val_add]
  have h1 : ((1 : Pos n)).val = 1 % (n + 1) := rfl
  rw [h1, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- Every arc is an interval or the complement of an interval of positions. -/
theorem LW_arc_cyc {n : ℕ} (a : Pos n) (k : ℕ) :
    ∃ c d : ℕ, (∀ p : Pos n, p ∈ arc a k ↔ c ≤ p.val ∧ p.val < d) ∨
      (∀ p : Pos n, p ∈ arc a k ↔ p.val < c ∨ d ≤ p.val) := by
  have hmem : ∀ p : Pos n, p ∈ arc a k ↔ ∃ i : Pos n, i.val < k ∧ a + i = p := by
    intro p; simp only [arc, initial, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have ha := a.isLt
  by_cases hk : a.val + k ≤ n + 1
  · refine ⟨a.val, a.val + k, Or.inl ?_⟩
    intro p
    have hp := p.isLt
    rw [hmem]; constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨p.val - a.val, by omega⟩, by simp only []; omega, ?_⟩
      apply Fin.ext
      rw [Fin.val_add]
      simp only []
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · refine ⟨a.val + k - (n + 1), a.val, Or.inr ?_⟩
    intro p
    have hp := p.isLt
    rw [hmem]; constructor
    · rintro ⟨i, hi, rfl⟩
      have hi2 := i.isLt
      rw [Fin.val_add]
      by_cases h : a.val + i.val < n + 1
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [LW_mod_sub _ _ (by omega) (by omega)]; omega
    · intro h
      by_cases hpa : a.val ≤ p.val
      · refine ⟨⟨p.val - a.val, by omega⟩, by simp only []; omega, ?_⟩
        apply Fin.ext
        rw [Fin.val_add]
        simp only []
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨⟨p.val + (n + 1) - a.val, by omega⟩, by simp only []; omega, ?_⟩
        apply Fin.ext
        rw [Fin.val_add]
        simp only []
        rw [LW_mod_sub _ _ (by omega) (by omega)]; omega

/-- A word that is monotone up to label q and antitone from q on has at most three runs
    in the preimage of every arc. -/
theorem LW_runs_le {n : ℕ} (w : Word n) (q : ℕ) (hq : q ≤ n)
    (hup : ∀ i j : Pos n, i ≤ j → j.val ≤ q → (w i).val ≤ (w j).val)
    (hdn : ∀ i j : Pos n, q ≤ i.val → i ≤ j → (w j).val ≤ (w i).val)
    (a : Pos n) (k : ℕ) : runs (univ.filter (fun i => w i ∈ arc a k)) ≤ 3 := by
  obtain ⟨c, d, hP⟩ := LW_arc_cyc a k
  unfold runs
  set E := (univ.filter (fun i => w i ∈ arc a k)).filter
    (fun i => i.val = n ∨ i + 1 ∉ univ.filter (fun i => w i ∈ arc a k)) with hE
  have hEmem : ∀ i : Pos n, i ∈ E ↔ (w i ∈ arc a k ∧ (i.val = n ∨ w (i + 1) ∉ arc a k)) := by
    intro i; simp [hE]
  have key : ∀ i j : Pos n, i ∈ E → j ∈ E → i < j →
      ¬ (j.val < q) ∧ ¬ (q ≤ i.val ∧ j.val < n) := by
    intro i j hi hj hij
    rw [hEmem] at hi hj
    have hijv : i.val < j.val := hij
    have hjn := j.isLt
    have hi1 := LW_val_succ i (by omega)
    have hi' : w (i + 1) ∉ arc a k := by
      rcases hi.2 with h | h
      · omega
      · exact h
    constructor
    · intro hjq
      have hj1 := LW_val_succ j (by omega)
      have hj' : w (j + 1) ∉ arc a k := by
        rcases hj.2 with h | h
        · omega
        · exact h
      have m1 := hup i (i + 1) (by rw [Fin.le_def]; omega) (by omega)
      have m2 := hup (i + 1) j (by rw [Fin.le_def]; omega) (by omega)
      have m3 := hup j (j + 1) (by rw [Fin.le_def]; omega) (by omega)
      have a1 := hi.1
      have a3 := hj.1
      rcases hP with hP | hP
      · rw [hP] at a1 a3 hi' hj'; omega
      · rw [hP] at a1 a3 hi' hj'; omega
    · rintro ⟨hqi, hjq⟩
      have hj1 := LW_val_succ j (by omega)
      have hj' : w (j + 1) ∉ arc a k := by
        rcases hj.2 with h | h
        · omega
        · exact h
      have m1 := hdn i (i + 1) (by omega) (by rw [Fin.le_def]; omega)
      have m2 := hdn (i + 1) j (by omega) (by rw [Fin.le_def]; omega)
      have m3 := hdn j (j + 1) (by omega) (by rw [Fin.le_def]; omega)
      have a1 := hi.1
      have a3 := hj.1
      rcases hP with hP | hP
      · rw [hP] at a1 a3 hi' hj'; omega
      · rw [hP] at a1 a3 hi' hj'; omega
  let g : Pos n → Fin 3 := fun i => if i.val < q then 0 else if i.val < n then 1 else 2
  have hg : ∀ i j : Pos n, i ∈ E → j ∈ E → i < j → g i ≠ g j := by
    intro i j hi hj hij
    obtain ⟨k1, k2⟩ := key i j hi hj hij
    have hijv : i.val < j.val := hij
    have hjn := j.isLt
    simp only [g]
    split_ifs <;> omega
  have hinj : Set.InjOn g (E : Set (Pos n)) := by
    intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hg i j hi hj h hij
    · exact hg j i hj hi h hij.symm
  have := Finset.card_le_card_of_injOn (t := (univ : Finset (Fin 3))) g (fun _ _ => by simp) hinj
  simpa using this

/-- Position function of the family: pair number j < m consists of the positions 2j+1, 2j+2;
    one of them goes on the way up (label j+1), the other on the way down (label 2m-j). -/
def LW_f (m : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i ≤ m then 2 * i - 1 + e (i - 1) else 2 * (2 * m - i) + 2 - e (2 * m - i)

theorem LW_f_zero (m : ℕ) (e : ℕ → ℕ) : LW_f m e 0 = 0 := by simp [LW_f]

theorem LW_f_low (m : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) :
    LW_f m e i = 2 * i - 1 + e (i - 1) ∧ 2 * i - 1 ≤ LW_f m e i ∧ LW_f m e i ≤ 2 * i := by
  have := he (i - 1)
  unfold LW_f
  rw [if_neg (by omega), if_pos h2]; omega

theorem LW_f_high (m : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) (i : ℕ) (h1 : m < i) (h2 : i ≤ 2 * m) :
    LW_f m e i = 2 * (2 * m - i) + 2 - e (2 * m - i) ∧ 2 * (2 * m - i) + 1 ≤ LW_f m e i ∧
      LW_f m e i ≤ 2 * (2 * m - i) + 2 := by
  have := he (2 * m - i)
  unfold LW_f
  rw [if_neg (by omega), if_neg (by omega)]; omega

theorem LW_f_le (m : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) (i : ℕ) (h2 : i ≤ 2 * m) :
    LW_f m e i ≤ 2 * m := by
  by_cases h0 : i = 0
  · subst h0; rw [LW_f_zero]; omega
  by_cases hm : i ≤ m
  · have := LW_f_low m e he i (by omega) hm; omega
  · have := LW_f_high m e he i (by omega) h2; omega

theorem LW_f_pair (m : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) :
    LW_f m e i + LW_f m e (2 * m + 1 - i) = 4 * i - 1 := by
  have a := (LW_f_low m e he i h1 h2).1
  have b := (LW_f_high m e he (2 * m + 1 - i) (by omega) (by omega)).1
  have hh : 2 * m - (2 * m + 1 - i) = i - 1 := by omega
  rw [hh] at b
  have := he (i - 1)
  omega

theorem LW_f_lt (m : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) (i j : ℕ) (hij : i < j) (hj : j ≤ 2 * m) :
    LW_f m e i ≠ LW_f m e j := by
  by_cases h0 : i = 0
  · subst h0; rw [LW_f_zero]
    by_cases hm : j ≤ m
    · have := LW_f_low m e he j (by omega) hm; omega
    · have := LW_f_high m e he j (by omega) hj; omega
  by_cases hjm : j ≤ m
  · have := LW_f_low m e he j (by omega) hjm
    have := LW_f_low m e he i (by omega) (by omega); omega
  by_cases him : i ≤ m
  · have A := LW_f_low m e he i (by omega) him
    have B := LW_f_high m e he j (by omega) hj
    by_cases hp : j = 2 * m + 1 - i
    · have := LW_f_pair m e he i (by omega) him
      rw [← hp] at this; omega
    · omega
  · have := LW_f_high m e he j (by omega) hj
    have := LW_f_high m e he i (by omega) (by omega); omega

/-- The label of the peak. -/
def LW_q (m : ℕ) (e : ℕ → ℕ) : ℕ := if LW_f m e m = 2 * m then m else m + 1

theorem LW_q_spec (m : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) :
    LW_q m e ≤ 2 * m ∧ m ≤ LW_q m e ∧ LW_q m e ≤ m + 1 ∧ LW_f m e (LW_q m e) = 2 * m := by
  unfold LW_q
  split_ifs with h
  · refine ⟨by omega, le_refl _, by omega, h⟩
  · have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; rw [LW_f_zero] at h; omega
      · exact h0
    have A := LW_f_low m e he m hm (le_refl _)
    have B := LW_f_pair m e he m hm (le_refl _)
    have hh : 2 * m + 1 - m = m + 1 := by omega
    rw [hh] at B
    refine ⟨by omega, by omega, le_refl _, by omega⟩

theorem LW_f_up (m : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ LW_q m e) : LW_f m e i ≤ LW_f m e j := by
  obtain ⟨q1, q2, q3, q4⟩ := LW_q_spec m e he
  rcases Nat.eq_or_lt_of_le hij with h | h
  · subst h; exact le_refl _
  by_cases hjm : j ≤ m
  · have B := LW_f_low m e he j (by omega) hjm
    by_cases h0 : i = 0
    · subst h0; rw [LW_f_zero]; omega
    · have A := LW_f_low m e he i (by omega) (by omega); omega
  · have hjq : j = LW_q m e := by omega
    rw [hjq, q4]
    exact LW_f_le m e he i (by omega)

theorem LW_f_dn (m : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) (i j : ℕ) (hij : i ≤ j)
    (hi : LW_q m e ≤ i) (hj : j ≤ 2 * m) : LW_f m e j ≤ LW_f m e i := by
  obtain ⟨q1, q2, q3, q4⟩ := LW_q_spec m e he
  rcases Nat.eq_or_lt_of_le hij with h | h
  · subst h; exact le_refl _
  by_cases him : m < i
  · have A := LW_f_high m e he i him (by omega)
    have B := LW_f_high m e he j (by omega) hj
    omega
  · have hiq : i = LW_q m e := by omega
    rw [hiq, q4]
    exact LW_f_le m e he j hj

def LW_e (m : ℕ) (b : Fin m → Bool) (j : ℕ) : ℕ :=
  if h : j < m then (if b ⟨j, h⟩ then 1 else 0) else 0

theorem LW_e_le (m : ℕ) (b : Fin m → Bool) : ∀ j, LW_e m b j ≤ 1 := by
  intro j; unfold LW_e; split_ifs <;> omega

def LW_w (m : ℕ) (b : Fin m → Bool) : Word (2 * m) :=
  fun i => ⟨LW_f m (LW_e m b) i.val,
    Nat.lt_succ_of_le (LW_f_le m _ (LW_e_le m b) i.val (Nat.le_of_lt_succ i.isLt))⟩

theorem LW_w_val (m : ℕ) (b : Fin m → Bool) (i : Pos (2 * m)) :
    (LW_w m b i).val = LW_f m (LW_e m b) i.val := rfl

theorem LW_w_rooted (m : ℕ) (b : Fin m → Bool) : rooted (LW_w m b) := by
  refine ⟨?_, ?_⟩
  · apply Fin.ext; rw [LW_w_val]; exact LW_f_zero m _
  · rw [← Finite.injective_iff_bijective]
    intro i j hij
    have hv : LW_f m (LW_e m b) i.val = LW_f m (LW_e m b) j.val := by
      rw [← LW_w_val, ← LW_w_val, hij]
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact LW_f_lt m _ (LW_e_le m b) i.val j.val h (by omega) hv
    · exact LW_f_lt m _ (LW_e_le m b) j.val i.val h (by omega) hv.symm

theorem LW_w_inter (m : ℕ) (b : Fin m → Bool) : interleaving (LW_w m b) ≤ 3 := by
  unfold interleaving
  apply Finset.sup_le
  intro a _
  apply Finset.sup_le
  intro k _
  obtain ⟨q1, q2, q3, q4⟩ := LW_q_spec m _ (LW_e_le m b)
  apply LW_runs_le (LW_w m b) (LW_q m (LW_e m b)) q1
  · intro i j hij hj
    rw [LW_w_val, LW_w_val]
    exact LW_f_up m _ (LW_e_le m b) i.val j.val hij hj
  · intro i j hi hij
    rw [LW_w_val, LW_w_val]
    exact LW_f_dn m _ (LW_e_le m b) i.val j.val hij hi (Nat.le_of_lt_succ j.isLt)

theorem LW_w_inj (m : ℕ) : Function.Injective (LW_w m) := by
  intro b b' h
  funext j
  have hj := j.isLt
  have hv : LW_f m (LW_e m b) (j.val + 1) = LW_f m (LW_e m b') (j.val + 1) := by
    have := congrArg (fun w : Word (2 * m) => (w ⟨j.val + 1, by omega⟩).val) h
    simpa [LW_w_val] using this
  have A := (LW_f_low m _ (LW_e_le m b) (j.val + 1) (by omega) (by omega)).1
  have B := (LW_f_low m _ (LW_e_le m b') (j.val + 1) (by omega) (by omega)).1
  have hh : j.val + 1 - 1 = j.val := by omega
  rw [hh] at A B
  have he : LW_e m b j.val = LW_e m b' j.val := by omega
  unfold LW_e at he
  rw [dif_pos hj, dif_pos hj] at he
  cases hb : b j <;> cases hb' : b' j <;> simp [hb, hb'] at he ⊢

/-- LOW: exponentially many words with at most three runs. -/
theorem L_low : ∀ m : ℕ, 2 ^ m ≤ (eligible (2 * m) 3).card := by
  intro m
  have hsub : (univ : Finset (Fin m → Bool)).image (LW_w m) ⊆ eligible (2 * m) 3 := by
    intro w hw
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw
    unfold eligible
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, LW_w_rooted m b, LW_w_inter m b⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (LW_w_inj m), Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hc
  exact hc

theorem GL_eq (n r : ℕ) : eligible n r = candidates n r := by
  ext w
  simp only [eligible, candidates, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc⟩ := L_enc n r w h1 h2
    exact ⟨⟨c, hc⟩, h1, h2⟩
  · rintro ⟨_, h⟩
    exact h

theorem GL_card (n r : ℕ) : (eligible n r).card ≤ (r+2)^(2*(n+1)) := by
  rw [GL_eq]
  calc (candidates n r).card
      ≤ (univ.image (recover (n:=n) (r:=r))).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (univ : Finset (Code n r)).card := Finset.card_image_le
    _ = (r+2)^(2*(n+1)) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, pow_mul, pow_two]

theorem GL_exact (n r : ℕ) :
    exactCount n (r+1) = (eligible n (r+1)).card - (eligible n r).card := by
  have h : eligible n (r+1) =
      (univ.filter (fun w : Word n => rooted w ∧ interleaving w = r+1)) ∪ eligible n r := by
    ext w
    simp only [eligible, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : interleaving w = r+1
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, by omega⟩
  have hd : Disjoint (univ.filter (fun w : Word n => rooted w ∧ interleaving w = r+1))
      (eligible n r) := by
    rw [Finset.disjoint_left]
    intro w hw hw2
    simp only [eligible, mem_filter, mem_univ, true_and] at hw hw2
    omega
  have hc := Finset.card_union_of_disjoint hd
  rw [← h] at hc
  unfold exactCount
  omega

theorem GL_lim (r : ℕ) (C : ℝ) (hC : 0 ≤ C) : Filter.Tendsto
    (fun n : ℕ => C^n*((eligible n r).card:ℝ)/(n.factorial:ℝ)) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto
      (fun n : ℕ => ((r:ℝ)+2)^2 * ((C*((r:ℝ)+2)^2)^n/(n.factorial:ℝ))) Filter.atTop (nhds 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (C*((r:ℝ)+2)^2)).const_mul (((r:ℝ)+2)^2)
    simpa using this
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h0
  have hcard : ((eligible n r).card : ℝ) ≤ ((r:ℝ)+2)^(2*(n+1)) := by
    have := GL_card n r
    exact_mod_cast this
  have hf : (0:ℝ) < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have e : ((r:ℝ)+2)^2 * ((C*((r:ℝ)+2)^2)^n/(n.factorial:ℝ))
      = C^n * ((r:ℝ)+2)^(2*(n+1)) / (n.factorial:ℝ) := by
    rw [mul_pow, ← pow_mul, mul_add, pow_add]
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ hf.le
  exact mul_le_mul_of_nonneg_left hcard (pow_nonneg hC n)

/-- GLUE: the target, from L_enc and L_low. -/
theorem assembled : (∀ n r : ℕ,
    eligible n r = candidates n r ∧
    (eligible n r).card ≤ (r+2)^(2*(n+1)) ∧
    exactCount n (r+1) = (eligible n (r+1)).card - (eligible n r).card) ∧
    (∀ (r : ℕ) (C : ℝ), 0 ≤ C → Filter.Tendsto
      (fun n : ℕ => C^n*((eligible n r).card:ℝ)/(n.factorial:ℝ)) Filter.atTop (nhds 0)) ∧
    (∀ m : ℕ, 2^m ≤ (eligible (2*m) 3).card) :=
  ⟨fun n r => ⟨GL_eq n r, GL_card n r, GL_exact n r⟩, GL_lim, L_low⟩

theorem OMA.solution : type_of% @OMA.S_mo_340100.main := assembled
