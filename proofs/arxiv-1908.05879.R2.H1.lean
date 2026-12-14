import OMAReductions.R_arxiv_1908_05879_R2

-- Credit: @ethduke
/-!
Encode each cell by its family tag and the multiset of distances
to its omitted vertices, measured at its anchor. Equal codes give
equal profiles on the omitted set by swapping the cells. The equal
whole-graph profiles then force equal landmark profiles as well.
Disjointness lets us sum these local costs without paying twice.
-/

namespace OMA.CellCount
open Finset SimpleGraph OMA.S_arxiv_1908_05879
variable {V : Type} (G : SimpleGraph V)
noncomputable def prof (S : Finset V) (u : V) := S.val.map (G.dist u)

lemma prof_add {S T : Finset V} [DecidableEq V] (d : Disjoint S T) (u : V) :
    prof G (S ∪ T) u = prof G S u + prof G T u := by
  unfold prof
  rw [← disjUnion_eq_union S T d]
  exact Multiset.map_add _ _ _

lemma prof_split [DecidableEq V] {S T : Finset V} (sub : S ⊆ T) (u : V) :
    prof G T u = prof G S u + prof G (T \ S) u := by
  have h := prof_add G (S := S) (T := T \ S) Finset.disjoint_sdiff u
  rwa [union_sdiff_of_subset sub] at h

variable [Fintype V]

/-- The supports are disjoint, including across groups. Within one group,
    the anchors agree outside the two supports. Distances to an opposite
    support factor through the distance from that support's own anchor.
    At a fork of a tree one may take shift d = d + 2. -/
structure Pack (ι : Type) where
  anchor : ι → V
  cell : ι → Finset V
  tag : ι → ℕ
  distinct : Function.Injective anchor
  apart : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  whole : ∀ i j, tag i = tag j → prof G univ (anchor i) = prof G univ (anchor j)
  outside : ∀ i j, tag i = tag j → ∀ x, x ∉ cell i → x ∉ cell j →
    G.dist (anchor i) x = G.dist (anchor j) x
  across : ∀ i j, tag i = tag j → i ≠ j → ∀ x ∈ cell i,
    G.dist (anchor j) x = G.dist (anchor i) x + 2

variable {G} {ι : Type} (P : Pack G ι)

lemma shifted {i j : ι} (ht : P.tag i = P.tag j) (ne : i ≠ j)
    {S : Finset V} (hs : S ⊆ P.cell i) :
    prof G S (P.anchor j) = (prof G S (P.anchor i)).map (fun d => d+2) := by
  unfold prof
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x hx
  exact P.across i j ht ne x (hs hx)

variable [DecidableEq V]
noncomputable def code (W : Finset V) (i : ι) : ℕ × Multiset ℕ :=
  (P.tag i, prof G (P.cell i \ W) (P.anchor i))

theorem code_injective {W : Finset V} (res : IsMResolving G W) :
    Function.Injective (code P W) := by
  intro i j e
  by_contra ne
  have ht : P.tag i = P.tag j := congrArg Prod.fst e
  let A := P.cell i \ W
  let B := P.cell j \ W
  let U := (univ : Finset V) \ W
  have ha : A ⊆ P.cell i := sdiff_subset
  have hb : B ⊆ P.cell j := sdiff_subset
  have eq : prof G A (P.anchor i) = prof G B (P.anchor j) := congrArg Prod.snd e
  have cross : prof G A (P.anchor j) = prof G B (P.anchor i) := by
    rw [shifted P ht ne ha, shifted P ht.symm (Ne.symm ne) hb, eq]
  have dis := (P.apart i j ne).mono ha hb
  have sub : A ∪ B ⊆ U := by
    intro x hx
    apply mem_sdiff.mpr
    refine ⟨mem_univ x, ?_⟩
    rcases mem_union.mp hx with h|h
    · exact (mem_sdiff.mp h).2
    · exact (mem_sdiff.mp h).2
  have rest : prof G (U \ (A ∪ B)) (P.anchor i) =
      prof G (U \ (A ∪ B)) (P.anchor j) := by
    apply Multiset.map_congr rfl
    intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp (show x ∈ U \ (A ∪ B) from hx)
    have hw := (mem_sdiff.mp h).2
    exact P.outside i j ht x
      (fun hi => h' (mem_union_left _ (mem_sdiff.mpr ⟨hi,hw⟩)))
      (fun hj => h' (mem_union_right _ (mem_sdiff.mpr ⟨hj,hw⟩)))
  have same : prof G U (P.anchor i) = prof G U (P.anchor j) := by
    rw [prof_split G sub, prof_split G sub (P.anchor j), rest, prof_add G dis,
      prof_add G dis, cross, eq, add_comm (prof G B (P.anchor j)) (prof G B (P.anchor i))]
  have all := P.whole i j ht
  rw [prof_split G (subset_univ W), prof_split G (subset_univ W) (P.anchor j)] at all
  change prof G W (P.anchor i) + prof G U (P.anchor i) =
    prof G W (P.anchor j) + prof G U (P.anchor j) at all
  rw [same] at all
  exact res _ _ (P.distinct.ne ne) (add_right_cancel all)

variable [Fintype ι]
theorem omissions (W : Finset V) :
    (∑ i, (code P W i).2.card) ≤ Fintype.card V - W.card := by
  let A := fun i => P.cell i \ W
  have pair : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact (P.apart i j ne).mono sdiff_subset sdiff_subset
  have sub : (univ.biUnion A) ⊆ univ \ W := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
  have h := card_le_card sub
  rw [card_biUnion pair, card_sdiff_of_subset (subset_univ W), card_univ] at h
  simpa only [code, prof, Multiset.card_map, Finset.card, A] using h

/-- Each possible cheap code can discount the target cost at most once. -/
theorem pack_cost {W : Finset V} (res : IsMResolving G W)
    (k : ℕ → ℕ) (dict : Finset (ℕ × Multiset ℕ))
    (covers : ∀ i, (code P W i).2.card < k (P.tag i) → code P W i ∈ dict) :
    (∑ i, k (P.tag i)) ≤ Fintype.card V - W.card +
      ∑ c ∈ dict, (k c.1 - c.2.card) := by
  classical
  let f : ℕ × Multiset ℕ → ℕ := fun c => k c.1 - c.2.card
  have h : (∑ i, f (code P W i)) ≤ ∑ c ∈ dict, f c := by
    let I := univ.filter (fun i => (code P W i).2.card < k (P.tag i))
    have shrink : (∑ i, f (code P W i)) = ∑ i ∈ I, f (code P W i) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi h
      have notlt : ¬(code P W i).2.card < k (P.tag i) := fun hlt =>
        h (mem_filter.mpr ⟨hi,hlt⟩)
      exact Nat.sub_eq_zero_of_le (le_of_not_gt notlt)
    rw [shrink, ← sum_image (code_injective P res).injOn]
    apply sum_le_sum_of_subset_of_nonneg
    · intro c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact covers i (mem_filter.mp hi).2
    · exact fun _ _ _ => Nat.zero_le _
  calc
    _ ≤ ∑ i, ((code P W i).2.card + f (code P W i)) := by
      refine sum_le_sum fun i _ => ?_
      change k (P.tag i) ≤ (code P W i).2.card + (k (P.tag i) - (code P W i).2.card)
      omega
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add (omissions P W) h

end OMA.CellCount

namespace OMA.CellCount
open Finset SimpleGraph OMA.S_arxiv_1908_05879
variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
  {G : SimpleGraph V} (P : Pack G ι)

theorem pack_one {W : Finset V} (res : IsMResolving G W) :
    Fintype.card ι ≤ (Fintype.card V - W.card) + (univ.image P.tag).card := by
  classical
  let Z := fun t : ℕ => (t, (0 : Multiset ℕ))
  let D := (univ.image P.tag).image Z
  have cheap (i : ι) (h : (code P W i).2.card < 1) : code P W i ∈ D := by
    have hz : (code P W i).2 = 0 := Multiset.card_eq_zero.mp (by omega)
    exact mem_image.mpr ⟨P.tag i, mem_image_of_mem _ (mem_univ _), Prod.ext rfl hz.symm⟩
  have h := pack_cost P res (fun _ => 1) D cheap
  have upper : (∑ c ∈ D, (1 - c.2.card)) ≤ (univ.image P.tag).card := by
    calc
      _ ≤ ∑ _c ∈ D, (1 : ℕ) := sum_le_sum (fun _ _ => Nat.sub_le _ _)
      _ = D.card := by simp
      _ ≤ _ := card_image_le
  simpa using h.trans (Nat.add_le_add_left upper (Fintype.card V - W.card))

/-- For one family with radius at most r−1 there are at most r one-hole
codes and one empty code. Count the empty code twice. -/
theorem pack_two {W : Finset V} (res : IsMResolving G W)
    (t r : ℕ) (tag : ∀ i, P.tag i = t)
    (height : ∀ i, ∀ x ∈ P.cell i, G.dist (P.anchor i) x < r) :
    2 * Fintype.card ι ≤ Fintype.card V - W.card + (r + 2) := by
  classical
  let F := fun d : ℕ => (t, ({d} : Multiset ℕ))
  let Z := (t, (0 : Multiset ℕ))
  let D := insert Z ((range r).image F)
  have cheap (i : ι) (h : (code P W i).2.card < 2) : code P W i ∈ D := by
    let A := P.cell i \ W
    have ha : A.card < 2 := by simpa only [code, prof, Multiset.card_map, Finset.card] using h
    change (P.tag i, prof G A (P.anchor i)) ∈ D
    rw [tag]
    rcases Nat.eq_zero_or_pos A.card with hz | hp
    · rw [card_eq_zero.mp hz]
      exact mem_insert_self _ _
    · obtain ⟨x,hx⟩ := card_eq_one.mp (show A.card = 1 by omega)
      have inA : x ∈ A := by rw [hx]; simp
      rw [hx]
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨G.dist (P.anchor i) x, mem_range.mpr (height i x (mem_sdiff.mp inA).1),rfl⟩
  have h := pack_cost P res (fun _ => 2) D cheap
  have hZ : Z ∉ (range r).image F := by simp [Z,F]
  have sum : (∑ c ∈ D, (2 - c.2.card)) ≤ r + 2 := by
    unfold D
    rw [sum_insert hZ, sum_image (show Set.InjOn F ↑(range r) from by
      intro x _ y _ e; simpa [F] using e)]
    simp [Z,F,Nat.add_comm]
  have h' := h.trans (Nat.add_le_add_left sum (Fintype.card V - W.card))
  simpa [Nat.mul_comm] using h'

end OMA.CellCount

open OMA.CellCount
theorem OMA.solution : OMA.R_arxiv_1908_05879_R2.H1 := by
  classical
  intro V _ G W res ι _ a C g inj dis whole outside across
  let P : Pack G ι := ⟨a,C,g,inj,dis,whole,outside,across⟩
  exact ⟨pack_one P res, pack_two P res⟩
