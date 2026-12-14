import OMAStatements.S_arxiv_1908_05879

-- Credit: @ethduke
-- uses note #703881
-- uses note #703895
/-!
A reduction by counting omissions and testing local exchanges.

The first step is a packing inequality valid on arbitrary finite graphs.
For sibling branches with identical layer sizes take the branch roots as
anchors a, the disjoint branches as cells C, and group matching branches
with a common label g. A resolver forces distinct omitted-distance multisets
within each group. At most one can be empty. In a single group of radius
less than r, at most r more can be singletons.

The second step asks for a strict improvement on a nonspanning tree
after excluding all packings that pay for the diameter. The crossed
multiset equations require a collision after every one- and two-site
deletion. The improvement may change sites. It need not reach the final
bound in one move. The proof below derives the equations by minimality.

The sharpness certificate adapts hkvst's board notes 703881 and 703895.
-/

namespace OMA.R_arxiv_1908_05879_R2
open SimpleGraph Finset OMA.S_arxiv_1908_05879

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (W : Finset V), IsMResolving G W →
  ∀ (ι : Type) [Fintype ι] (a : ι → V) (C : ι → Finset V) (g : ι → ℕ),
    Function.Injective a →
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
    (∀ i j, g i = g j →
      univ.val.map (G.dist (a i)) = univ.val.map (G.dist (a j))) →
    (∀ i j, g i = g j → ∀ x, x ∉ C i → x ∉ C j → G.dist (a i) x = G.dist (a j) x) →
    (∀ i j, g i = g j → i ≠ j → ∀ x ∈ C i, G.dist (a j) x = G.dist (a i) x + 2) →
    Fintype.card ι ≤ Fintype.card V - W.card + (univ.image g).card ∧
    ∀ t r : ℕ, (∀ i, g i = t) → (∀ i, ∀ x ∈ C i, G.dist (a i) x < r) →
      2 * Fintype.card ι ≤ Fintype.card V - W.card + (r + 2)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
  G.diam + 1 < Fintype.card V →
  (∀ (ι : Type) [Fintype ι] (a : ι → V) (C : ι → Finset V) (g : ι → ℕ),
    Function.Injective a →
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
    (∀ i j, g i = g j →
      univ.val.map (G.dist (a i)) = univ.val.map (G.dist (a j))) →
    (∀ i j, g i = g j → ∀ x, x ∉ C i → x ∉ C j → G.dist (a i) x = G.dist (a j) x) →
    (∀ i j, g i = g j → i ≠ j → ∀ x ∈ C i, G.dist (a j) x = G.dist (a i) x + 2) →
    Fintype.card ι + 1 < G.diam + (univ.image g).card ∧
    ∀ t r : ℕ, (∀ i, g i = t) → (∀ i, ∀ x ∈ C i, G.dist (a i) x < r) →
      2 * Fintype.card ι + 1 < G.diam + (r + 2)) →
  ∀ W : Finset V, IsMResolving G W →
  Fintype.card V + 1 < W.card + G.diam →
  let f := fun u => W.val.map (G.dist u)
  (∀ x ∈ W, ∃ u v : V, u ≠ v ∧ G.dist u x ≠ G.dist v x ∧
    G.dist v x ::ₘ f u = G.dist u x ::ₘ f v) →
  (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ u v : V, u ≠ v ∧
    G.dist v x ::ₘ G.dist v y ::ₘ f u =
    G.dist u x ::ₘ G.dist u y ::ₘ f v) →
  ∃ U : Finset V, IsMResolving G U ∧ U.card < W.card

lemma le_length_add {V : Type} {G : SimpleGraph V} (f : V → ℕ)
    (hf : ∀ a b, G.Adj a b → f a ≤ f b + 1) :
    ∀ {a v : V} (p : G.Walk a v), f a ≤ p.length + f v
  | _, _, .nil => by simp
  | _, _, .cons h p => by
      have h1 := le_length_add f hf p
      have h2 := hf _ _ h
      simp only [Walk.length_cons]
      omega

lemma exists_walk_of_desc {V : Type} {G : SimpleGraph V} (v : V) (f : V → ℕ)
    (h0 : ∀ a, f a = 0 → a = v)
    (hstep : ∀ a, 0 < f a → ∃ b, G.Adj a b ∧ f b + 1 = f a) :
    ∀ (n : ℕ) (a : V), f a = n → ∃ p : G.Walk a v, p.length = n := by
  intro n
  induction n with
  | zero => intro a ha; obtain rfl := h0 a ha; exact ⟨.nil, rfl⟩
  | succ n ih =>
      intro a ha
      obtain ⟨b, hab, hb⟩ := hstep a (by omega)
      obtain ⟨p, hp⟩ := ih b (by omega)
      exact ⟨.cons hab p, by simp [hp]⟩

set_option maxHeartbeats 800000 in
lemma sharp : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree ∧
      (∃ W : Finset (Fin n), IsMResolving G W) ∧
      ∀ W : Finset (Fin n), IsMResolving G W → n + 1 ≤ W.card + G.diam := by
  let adjB (a b : Fin 5) : Bool :=
    decide ((a.val, b.val) ∈ [(0,1),(0,2),(0,3),(1,4)] ∨
      (b.val, a.val) ∈ [(0,1),(0,2),(0,3),(1,4)])
  let T : SimpleGraph (Fin 5) :=
    { Adj := fun a b => adjB a b = true
      symm := ⟨by decide +revert⟩
      loopless := ⟨by decide +revert⟩ }
  let : DecidableRel T.Adj := fun a b => inferInstanceAs (Decidable (adjB a b = true))
  have edges : T.edgeFinset.card + 1 = Fintype.card (Fin 5) := by decide +revert
  let D : Fin 5 → Fin 5 → ℕ :=
    ![![0, 1, 1, 1, 2], ![1, 0, 2, 2, 1], ![1, 2, 0, 2, 3], ![1, 2, 2, 0, 3], ![2, 1, 3, 3, 0]]

  let R := fun (W : Finset (Fin 5)) =>
    ∀ u v : Fin 5, u ≠ v → W.val.map (fun w => D u w) ≠ W.val.map (fun w => D v w)
  have cert :
      (∀ v a b, T.Adj a b → D a v ≤ D b v + 1) ∧
      (∀ a v, 0 < D a v → ∃ b, T.Adj a b ∧ D b v + 1 = D a v) := by
    decide +revert
  obtain ⟨D_lip,D_step⟩ := cert
  have dmax : ∀ a b, D a b ≤ 3 := by unfold D; decide
  have D_zero : ∀ a v, D a v = 0 → a = v := by unfold D; decide
  have D_diag : ∀ v, D v v = 0 := by unfold D; decide
  have ok : R {0,2,4} := by unfold R D; decide
  have lower : ∀ W : Finset (Fin 5), W.card < 3 → ¬ R W := by unfold R D; decide

  have walk_D (a v : Fin 5) : ∃ p : T.Walk a v, p.length = D a v :=
    exists_walk_of_desc v (fun a => D a v) (fun x => D_zero x v) (fun x => D_step x v) _ a rfl

  have T_connected : T.Connected := by
    rw [connected_iff]
    exact ⟨fun a v => (walk_D a v).elim fun p _ => ⟨p⟩, ⟨0⟩⟩

  have dist_eq (a v : Fin 5) : T.dist a v = D a v := by
    apply le_antisymm
    · obtain ⟨p, hp⟩ := walk_D a v
      exact hp ▸ dist_le p
    · obtain ⟨p, hp⟩ := (T_connected.preconnected a v).exists_walk_length_eq_dist
      have := le_length_add (fun x => D x v) (D_lip v) p
      simp only [hp, D_diag v] at this
      omega

  have T_isTree : T.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨T_connected, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    exact edges

  have T_ediam : T.ediam = 3 := by
    apply le_antisymm
    · rw [ediam_le_iff]
      intro u v
      rw [← (T_connected.preconnected u v).coe_dist_eq_edist, dist_eq]
      have : D u v ≤ 3 := dmax u v
      exact_mod_cast this
    · have h := T.edist_le_ediam (u := 4) (v := 2)
      rw [← (T_connected.preconnected 4 2).coe_dist_eq_edist, dist_eq] at h
      exact h

  have T_diam : T.diam = 3 := by
    simp [SimpleGraph.diam, T_ediam]

  have iffR (W : Finset (Fin 5)) : IsMResolving T W ↔ R W := by
    simp only [IsMResolving, R, dist_eq]
  refine ⟨5,T,T_isTree,⟨{0,2,4},(iffR _).2 ok⟩,?_⟩
  intro W hw
  rw [T_diam]
  by_contra h
  exact lower W (by omega) ((iffR W).1 hw)

variable {V : Type} {G : SimpleGraph V}

lemma distance_between (hc : G.Connected) (a : V) (k : ℕ) :
    ∀ n : ℕ, ∀ b : V, G.dist b a = n → k ≤ n → ∃ x : V, G.dist x a = k := by
  intro n
  induction n with
  | zero =>
    intro b e hk
    exact ⟨b,by omega⟩
  | succ n ih =>
    intro b e hk
    by_cases eq : k = n+1
    · exact ⟨b,e.trans eq.symm⟩
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist b a
    cases p with
    | nil => simp at hp e
    | @cons _ v _ h q =>
      have step : G.dist b a ≤ G.dist b v + G.dist v a := hc.dist_triangle
      rw [dist_eq_one_iff_adj.mpr h] at step
      rw [Walk.length_cons] at hp
      have hq := dist_le q
      exact ih v (by omega) (by omega)

lemma blocked_of_minimal {W : Finset V} (res : IsMResolving G W)
    (mn : ∀ U : Finset V, IsMResolving G U → W.card ≤ U.card) :
    ∀ x ∈ W, ∃ u v : V, u ≠ v ∧ G.dist u x ≠ G.dist v x ∧
      G.dist v x ::ₘ W.val.map (G.dist u) = G.dist u x ::ₘ W.val.map (G.dist v) := by
  let prof := fun (G : SimpleGraph V) (S : Finset V) (a : V) => S.val.map (G.dist a)
  classical
  intro x hx
  have bad : ¬ IsMResolving G (W.erase x) := by
    intro h
    have hle := mn _ h
    rw [card_erase_of_mem hx] at hle
    have := card_pos.mpr (show W.Nonempty from ⟨x,hx⟩)
    omega
  unfold IsMResolving at bad
  push Not at bad
  obtain ⟨u,v,ne,he⟩ := bad
  change prof G (W.erase x) u = prof G (W.erase x) v at he
  have drop (a : V) : prof G W a = G.dist a x ::ₘ prof G (W.erase x) a := by
    unfold prof
    rw [Finset.erase_val, ← Multiset.map_cons, Multiset.cons_erase (show x ∈ W.val from hx)]
  refine ⟨u,v,ne,?_,?_⟩
  · intro eq
    apply res u v ne
    change prof G W u = prof G W v
    rw [drop u,drop v,eq,he]
  · change G.dist v x ::ₘ prof G W u = G.dist u x ::ₘ prof G W v
    rw [drop u,drop v,he,Multiset.cons_swap]

lemma pair_blocked_of_minimal {W : Finset V}
    (mn : ∀ U : Finset V, IsMResolving G U → W.card ≤ U.card) :
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ u v : V, u ≠ v ∧
      G.dist v x ::ₘ G.dist v y ::ₘ W.val.map (G.dist u) =
      G.dist u x ::ₘ G.dist u y ::ₘ W.val.map (G.dist v) := by
  let prof := fun (G : SimpleGraph V) (S : Finset V) (a : V) => S.val.map (G.dist a)
  classical
  intro x hx y hy ne
  have hy' : y ∈ W.erase x := mem_erase.mpr ⟨Ne.symm ne,hy⟩
  let A := (W.erase x).erase y
  have bad : ¬ IsMResolving G A := by
    intro h
    have hle := mn _ h
    have hsmall := card_erase_lt_of_mem hx
    exact (not_le_of_gt hsmall) (hle.trans (card_le_card (erase_subset _ _)))
  unfold IsMResolving at bad
  push Not at bad
  obtain ⟨u,v,ne',he⟩ := bad
  change prof G A u = prof G A v at he
  have drop (a : V) : prof G W a = G.dist a x ::ₘ G.dist a y ::ₘ prof G A a := by
    unfold prof A
    rw [Finset.erase_val, ← Multiset.map_cons, Multiset.cons_erase (show y ∈ (W.erase x).val from hy'),
      Finset.erase_val, ← Multiset.map_cons, Multiset.cons_erase (show x ∈ W.val from hx)]
  refine ⟨u,v,ne',?_⟩
  change G.dist v x ::ₘ G.dist v y ::ₘ prof G W u =
    G.dist u x ::ₘ G.dist u y ::ₘ prof G W v
  rw [drop u,drop v,he]
  simp only [← Multiset.singleton_add]
  ac_rfl

variable [Fintype V]
theorem spanning_diameter (hc : G.Connected)
    (long : Fintype.card V ≤ G.diam + 1) :
    ∃ W : Finset V, IsMResolving G W ∧ W.card + G.diam ≤ Fintype.card V + 1 := by
  classical
  let : Nonempty V := hc.nonempty
  obtain ⟨b,a,h⟩ := G.exists_dist_eq_diam
  let f := fun x => G.dist x a
  have sub : range (G.diam+1) ⊆ univ.image f := by
    intro k hk
    obtain ⟨x,hx⟩ := distance_between hc a k G.diam b h (Nat.le_of_lt_succ (mem_range.mp hk))
    exact mem_image.mpr ⟨x,mem_univ _,hx⟩
  have lower := card_le_card sub
  rw [card_range] at lower
  have upper : (univ.image f).card ≤ Fintype.card V := card_image_le.trans_eq card_univ
  have inj : Set.InjOn f ↑(univ : Finset V) :=
    card_image_iff.mp (by rw [card_univ]; omega)
  refine ⟨{a},?_,?_⟩
  · intro u v ne eq
    simp only [singleton_val, Multiset.map_singleton, Multiset.singleton_inj] at eq
    exact ne (inj (mem_univ _) (mem_univ _) eq)
  · rw [card_singleton]; omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_05879.main := by
  intro pack improve
  refine ⟨?_, sharp⟩
  intro V _ G tree given
  classical
  by_cases long : Fintype.card V ≤ G.diam + 1
  · exact spanning_diameter tree.connected long
  let S := (univ : Finset (Finset V)).filter (IsMResolving G)
  obtain ⟨W₀,h₀⟩ := given
  have ne : S.Nonempty := ⟨W₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  obtain ⟨W,hw,m⟩ := exists_min_image S Finset.card ne
  have res := (mem_filter.mp hw).2
  have mn (U : Finset V) (hu : IsMResolving G U) : W.card ≤ U.card :=
    m U (mem_filter.mpr ⟨mem_univ _,hu⟩)
  refine ⟨W,res,le_of_not_gt ?_⟩
  intro large
  have hwc := card_le_univ W
  have smaller : ∃ U : Finset V, IsMResolving G U ∧ U.card < W.card := by
    refine improve V G tree (lt_of_not_ge long) ?_ W res large
      (blocked_of_minimal res mn) (pair_blocked_of_minimal mn)
    intro ι _ a C g inj dis whole outside across
    obtain ⟨p,q⟩ := pack V G W res ι a C g inj dis whole outside across
    constructor
    · omega
    · intro t r tag ht
      have h := q t r tag ht
      omega
  obtain ⟨U,hU,lt⟩ := smaller
  exact lt.not_ge (mn U hU)

end OMA.R_arxiv_1908_05879_R2
