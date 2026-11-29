import OMAStatements.S_mo_159600

/-!
Proof for mo-159600: exactly 652 arrangements.

Plan.
1. Tiles are coded by the numbers `0, …, 15` (bit `s` of the code is side `s`), cells by
   `j = 4 * row + column`. An arrangement `P` gives the code list `ofP P` (cell 15 first).
2. The line rule is equivalent to a local rule on each cell `k`: its top side matches the bottom
   side of cell `k - 4` (or is blank on row 0), its left side matches the right side of cell
   `k - 1` (or is blank on column 0), and its right and bottom sides are blank on the border.
3. `dfs` fills the cells in the order `0, 1, …, 15`. On cell `k` the top and left bits are forced,
   and only the right and bottom bits are free (`offs`), so at most 4 codes are tried; a bit mask
   of the codes used so far rejects repeats. `mem_dfs` and `dfs_nodup` show that `dfs` lists every
   valid code list exactly once.
4. `cnt` computes the length of `dfs` without building the lists (`cnt_eq`). The kernel runs it
   in 20 separate pieces, cut at the 196 ways to fill the first 5 cells (`front`, `split`), so
   that no single check is large: `decide +kernel` on `chunk i = c_i` for `i < 20`.
-/

namespace MO159600Proof

open OMA.S_mo_159600

/-! ## Tiles and cells as numbers -/

/-- The code of a tile: bit `s` is set when the tile has a line on side `s`. -/
def enc (t : Fin 4 → Bool) : ℕ :=
  (t 0).toNat + 2 * (t 1).toNat + 4 * (t 2).toNat + 8 * (t 3).toNat

/-- Bit `s` of `n`, written with the primitive operations the kernel computes fast. -/
def bit (n s : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight n s)) 1

theorem bit_eq (n s : ℕ) : bit n s = n.testBit s := by
  have h1 : (1 &&& n >>> s) = n >>> s % 2 := Nat.one_and_eq_mod_two _
  show Nat.beq (1 &&& n >>> s) 1 = (1 &&& n >>> s != 0)
  rw [h1]
  rcases Nat.mod_two_eq_zero_or_one (n >>> s) with h | h <;> rw [h] <;> rfl

/-- The tile with code `n`. -/
def dec (n : ℕ) : Fin 4 → Bool := fun s => bit n s

/-- The cell with index `j = 4 * row + column`. -/
def cellOf (j : ℕ) : Fin 4 × Fin 4 :=
  (⟨j / 4 % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)

/-- The index `4 * row + column` of a cell. -/
def idx (x : Fin 4 × Fin 4) : ℕ := 4 * (x.1 : ℕ) + x.2

theorem enc_lt : ∀ t : Fin 4 → Bool, enc t < 16 := by decide +kernel

theorem bit_enc : ∀ (t : Fin 4 → Bool) (s : Fin 4), bit (enc t) s = t s := by
  decide +kernel

theorem tb0 : ∀ t : Fin 4 → Bool, bit (enc t) 0 = t 0 := fun t => bit_enc t 0
theorem tb1 : ∀ t : Fin 4 → Bool, bit (enc t) 1 = t 1 := fun t => bit_enc t 1
theorem tb2 : ∀ t : Fin 4 → Bool, bit (enc t) 2 = t 2 := fun t => bit_enc t 2
theorem tb3 : ∀ t : Fin 4 → Bool, bit (enc t) 3 = t 3 := fun t => bit_enc t 3

theorem enc_dec : ∀ n < 16, enc (dec n) = n := by decide +kernel

theorem cellOf_idx : ∀ x : Fin 4 × Fin 4, cellOf (idx x) = x := by decide +kernel

theorem idx_cellOf : ∀ j < 16, idx (cellOf j) = j := by decide +kernel

theorem idx_lt : ∀ x : Fin 4 × Fin 4, idx x < 16 := by decide +kernel

theorem dec_enc (t : Fin 4 → Bool) : dec (enc t) = t := funext (bit_enc t)

theorem enc_inj {t t' : Fin 4 → Bool} (h : enc t = enc t') : t = t' := by
  rw [← dec_enc t, h, dec_enc]

/-! ## The line rule as a local rule on each cell -/

/-- `y` is the cell across side `s` of `x`, as in the statement. -/
abbrev R (x : Fin 4 × Fin 4) (s : Fin 4) (y : Fin 4 × Fin 4) : Prop :=
  ((y.1 : ℕ) : ℤ) = (x.1 : ℕ) + dRow s ∧ ((y.2 : ℕ) : ℤ) = (x.2 : ℕ) + dCol s

theorem R0 : ∀ k < 16, ∀ y, R (cellOf k) 0 y ↔ 4 ≤ k ∧ y = cellOf (k - 4) := by decide +kernel
theorem R1 : ∀ k < 16, ∀ y, R (cellOf k) 1 y ↔ k % 4 ≠ 3 ∧ y = cellOf (k + 1) := by
  decide +kernel
theorem R2 : ∀ k < 16, ∀ y, R (cellOf k) 2 y ↔ k < 12 ∧ y = cellOf (k + 4) := by decide +kernel
theorem R3 : ∀ k < 16, ∀ y, R (cellOf k) 3 y ↔ k % 4 ≠ 0 ∧ y = cellOf (k - 1) := by
  decide +kernel

/-- The line rule of the statement. -/
def Match (P : Fin 4 × Fin 4 → Fin 4 → Bool) : Prop :=
  ∀ (x : Fin 4 × Fin 4) (s : Fin 4), P x s = true →
    ∃ y : Fin 4 × Fin 4, ((y.1 : ℕ) : ℤ) = (x.1 : ℕ) + dRow s ∧
      ((y.2 : ℕ) : ℤ) = (x.2 : ℕ) + dCol s ∧ P y (s + 2) = true

/-- The line rule at the four sides of cell `k`, one direction. -/
def M4 (P : Fin 4 × Fin 4 → Fin 4 → Bool) (k : ℕ) : Prop :=
  (P (cellOf k) 0 = true → 4 ≤ k ∧ P (cellOf (k - 4)) 2 = true) ∧
  (P (cellOf k) 1 = true → k % 4 ≠ 3 ∧ P (cellOf (k + 1)) 3 = true) ∧
  (P (cellOf k) 2 = true → k < 12 ∧ P (cellOf (k + 4)) 0 = true) ∧
  (P (cellOf k) 3 = true → k % 4 ≠ 0 ∧ P (cellOf (k - 1)) 1 = true)

/-- The local rule at cell `k`: top and left sides match the cells above and to the left, right
and bottom sides are blank on the border. -/
def EP (P : Fin 4 × Fin 4 → Fin 4 → Bool) (k : ℕ) : Prop :=
  (P (cellOf k) 0 = true ↔ 4 ≤ k ∧ P (cellOf (k - 4)) 2 = true) ∧
  (P (cellOf k) 3 = true ↔ k % 4 ≠ 0 ∧ P (cellOf (k - 1)) 1 = true) ∧
  (k % 4 = 3 → P (cellOf k) 1 = false) ∧ (12 ≤ k → P (cellOf k) 2 = false)

theorem match_iff_M4 (P : Fin 4 × Fin 4 → Fin 4 → Bool) : Match P ↔ ∀ k < 16, M4 P k := by
  constructor
  · intro h k hk
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · obtain ⟨y, hy1, hy2, hy3⟩ := h (cellOf k) 0 h0
      obtain ⟨h4, rfl⟩ := (R0 k hk y).1 ⟨hy1, hy2⟩
      exact ⟨h4, hy3⟩
    · obtain ⟨y, hy1, hy2, hy3⟩ := h (cellOf k) 1 h1
      obtain ⟨h4, rfl⟩ := (R1 k hk y).1 ⟨hy1, hy2⟩
      exact ⟨h4, hy3⟩
    · obtain ⟨y, hy1, hy2, hy3⟩ := h (cellOf k) 2 h2
      obtain ⟨h4, rfl⟩ := (R2 k hk y).1 ⟨hy1, hy2⟩
      exact ⟨h4, hy3⟩
    · obtain ⟨y, hy1, hy2, hy3⟩ := h (cellOf k) 3 h3
      obtain ⟨h4, rfl⟩ := (R3 k hk y).1 ⟨hy1, hy2⟩
      exact ⟨h4, hy3⟩
  · intro h x s hs
    obtain ⟨k, hk, rfl⟩ : ∃ k < 16, x = cellOf k := ⟨idx x, idx_lt x, (cellOf_idx x).symm⟩
    obtain ⟨h0, h1, h2, h3⟩ := h k hk
    fin_cases s
    · obtain ⟨hk', hy⟩ := h0 hs
      exact ⟨_, ((R0 k hk _).2 ⟨hk', rfl⟩).1, ((R0 k hk _).2 ⟨hk', rfl⟩).2, hy⟩
    · obtain ⟨hk', hy⟩ := h1 hs
      exact ⟨_, ((R1 k hk _).2 ⟨hk', rfl⟩).1, ((R1 k hk _).2 ⟨hk', rfl⟩).2, hy⟩
    · obtain ⟨hk', hy⟩ := h2 hs
      exact ⟨_, ((R2 k hk _).2 ⟨hk', rfl⟩).1, ((R2 k hk _).2 ⟨hk', rfl⟩).2, hy⟩
    · obtain ⟨hk', hy⟩ := h3 hs
      exact ⟨_, ((R3 k hk _).2 ⟨hk', rfl⟩).1, ((R3 k hk _).2 ⟨hk', rfl⟩).2, hy⟩

theorem M4_iff_EP (P : Fin 4 × Fin 4 → Fin 4 → Bool) :
    (∀ k < 16, M4 P k) ↔ ∀ k < 16, EP P k := by
  constructor
  · intro h k hk
    obtain ⟨h0, h1, h2, h3⟩ := h k hk
    refine ⟨⟨h0, fun ⟨hk4, ht⟩ => ?_⟩, ⟨h3, fun ⟨hk1, hl⟩ => ?_⟩, fun hb => ?_, fun hb => ?_⟩
    · have := ((h (k - 4) (by omega)).2.2.1 ht).2
      rwa [show k - 4 + 4 = k by omega] at this
    · have := ((h (k - 1) (by omega)).2.1 hl).2
      rwa [show k - 1 + 1 = k by omega] at this
    · cases e : P (cellOf k) 1
      · rfl
      · exact absurd hb (h1 e).1
    · cases e : P (cellOf k) 2
      · rfl
      · exact absurd hb (by have := (h2 e).1; omega)
  · intro h k hk
    obtain ⟨h0, h3, hr, hb⟩ := h k hk
    refine ⟨h0.1, fun e => ?_, fun e => ?_, h3.1⟩
    · have hk3 : k % 4 ≠ 3 := by
        intro hk3
        rw [hr hk3] at e
        exact Bool.false_ne_true e
      refine ⟨hk3, (h (k + 1) (by omega)).2.1.2 ⟨by omega, ?_⟩⟩
      rwa [show k + 1 - 1 = k by omega]
    · have hk12 : k < 12 := by
        by_contra hk12
        rw [hb (by omega)] at e
        exact Bool.false_ne_true e
      refine ⟨hk12, (h (k + 4) (by omega)).1.2 ⟨by omega, ?_⟩⟩
      rwa [show k + 4 - 4 = k by omega]

theorem match_iff (P : Fin 4 × Fin 4 → Fin 4 → Bool) : Match P ↔ ∀ k < 16, EP P k :=
  (match_iff_M4 P).trans (M4_iff_EP P)

/-! ## The search -/

/-- Entry `n` of a list, `0` past its end (written with recursors, for the kernel). -/
noncomputable def look (p : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ ih n => Nat.rec (motive := fun _ => ℕ) a (fun m _ => ih m) n) p

theorem look_zero (a : ℕ) (l : List ℕ) : look (a :: l) 0 = a := rfl

theorem look_succ (a : ℕ) (l : List ℕ) (n : ℕ) : look (a :: l) (n + 1) = look l n := rfl

/-- The local rule for the code `a` on cell `k`, where `bl` is the right bit of the code on the
left and `bt` the bottom bit of the code above. -/
abbrev EB (k a : ℕ) (bl bt : Bool) : Prop :=
  (bit a 0 = true ↔ 4 ≤ k ∧ bt = true) ∧ (bit a 3 = true ↔ k % 4 ≠ 0 ∧ bl = true) ∧
  (k % 4 = 3 → bit a 1 = false) ∧ (12 ≤ k → bit a 2 = false)

/-- The free part `2 * right + 4 * bottom` of a code on cell `k`: blank on the border. -/
def offs (k : ℕ) : List ℕ :=
  bif Nat.beq (Nat.mod k 4) 3 then (bif Nat.ble 12 k then [0] else [0, 4])
  else (bif Nat.ble 12 k then [0, 2] else [0, 2, 4, 6])

/-- The forced part `top + 8 * left` of a code on cell `k`. -/
def base3 (k : ℕ) (bl bt : Bool) : ℕ :=
  Nat.add (bif bt && Nat.ble 4 k then 1 else 0) (bif bl && !Nat.beq (Nat.mod k 4) 0 then 8 else 0)

/-- The forced part of the code on cell `k` after the codes `p` (last placed first). -/
noncomputable def base (k : ℕ) (p : List ℕ) : ℕ := base3 k (bit (look p 0) 1) (bit (look p 3) 2)

theorem offs_ok (bl bt : Bool) : ∀ k < 16, ∀ o ∈ offs k,
    base3 k bl bt + o < 16 ∧ EB k (base3 k bl bt + o) bl bt := by
  cases bl <;> cases bt <;> decide +kernel

theorem offs_all (bl bt : Bool) (k : ℕ) (hk : k < 16) : ∀ a < 16, EB k a bl bt →
    ∃ o ∈ offs k, a = base3 k bl bt + o := by
  interval_cases k <;> cases bl <;> cases bt <;> decide +kernel

theorem offs_nodup (k : ℕ) : (offs k).Nodup := by
  unfold offs
  generalize Nat.beq (Nat.mod k 4) 3 = b1
  generalize Nat.ble 12 k = b2
  cases b1 <;> cases b2 <;> decide

/-- The bit mask of the codes in a list. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | a :: p => maskOf p ||| 1 <<< a

theorem bit_maskOf (p : List ℕ) (a : ℕ) : bit (maskOf p) a = decide (a ∈ p) := by
  induction p with
  | nil => simp [maskOf, bit_eq]
  | cons b p ih =>
    rw [bit_eq] at ih ⊢
    simp only [maskOf, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow, List.mem_cons]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

/-- All fillings of `n` more cells, from cell `k` on, after the codes `p` with mask `u`. -/
noncomputable def dfs (n : ℕ) : ℕ → List ℕ → ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → ℕ → List (List ℕ)) (fun _ p _ => [p])
    (fun _ ih k p u => (offs k).flatMap fun o =>
      bif bit u (base k p + o) then []
      else ih (k + 1) ((base k p + o) :: p) (u ||| 1 <<< (base k p + o))) n

/-- The same search stopped after `n` cells, keeping the masks. -/
noncomputable def front (n : ℕ) : ℕ → List ℕ → ℕ → List (List ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → ℕ → List (List ℕ × ℕ)) (fun _ p u => [(p, u)])
    (fun _ ih k p u => (offs k).flatMap fun o =>
      bif bit u (base k p + o) then []
      else ih (k + 1) ((base k p + o) :: p) (u ||| 1 <<< (base k p + o))) n

theorem dfs_zero (k : ℕ) (p : List ℕ) (u : ℕ) : dfs 0 k p u = [p] := rfl

theorem dfs_succ (n k : ℕ) (p : List ℕ) (u : ℕ) :
    dfs (n + 1) k p u = (offs k).flatMap fun o =>
      bif bit u (base k p + o) then []
      else dfs n (k + 1) ((base k p + o) :: p) (u ||| 1 <<< (base k p + o)) := rfl

theorem front_zero (k : ℕ) (p : List ℕ) (u : ℕ) : front 0 k p u = [(p, u)] := rfl

theorem front_succ (n k : ℕ) (p : List ℕ) (u : ℕ) :
    front (n + 1) k p u = (offs k).flatMap fun o =>
      bif bit u (base k p + o) then []
      else front n (k + 1) ((base k p + o) :: p) (u ||| 1 <<< (base k p + o)) := rfl

theorem mem_bif {α : Type} {c : Bool} {X : List α} {l : α} :
    l ∈ (bif c then [] else X) ↔ c = false ∧ l ∈ X := by
  cases c <;> simp

/-- Placing the code `a` on cell `k` after the codes `p` (last placed first) is allowed. -/
def Child (k : ℕ) (p : List ℕ) (a : ℕ) : Prop :=
  a < 16 ∧ a ∉ p ∧ EB k a (bit (look p 0) 1) (bit (look p 3) 2)

/-- Every code of the list (last placed first) was allowed when it was placed. -/
def GoodR : List ℕ → Prop
  | [] => True
  | a :: p => Child p.length p a ∧ GoodR p

theorem goodR_append : ∀ q r : List ℕ, GoodR (q ++ r) → GoodR r
  | [], _, h => h
  | _ :: q, r, h => goodR_append q r h.2

theorem child_iff {k : ℕ} (hk : k < 16) (p : List ℕ) (a : ℕ) :
    (∃ o ∈ offs k, bit (maskOf p) (base k p + o) = false ∧ a = base k p + o) ↔
      Child k p a := by
  constructor
  · rintro ⟨o, ho, hm, rfl⟩
    obtain ⟨h1, h2⟩ := offs_ok (bit (look p 0) 1) (bit (look p 3) 2) k hk o ho
    refine ⟨h1, ?_, h2⟩
    rw [bit_maskOf, decide_eq_false_iff_not] at hm
    exact hm
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨o, ho, rfl⟩ := offs_all _ _ k hk a h1 h3
    refine ⟨o, ho, ?_, rfl⟩
    rw [bit_maskOf, decide_eq_false_iff_not]
    exact h2

theorem mem_dfs : ∀ n k (p : List ℕ), k + n = 16 → p.length = k → GoodR p →
    ∀ l, l ∈ dfs n k p (maskOf p) ↔ (∃ q : List ℕ, q.length = n ∧ l = q ++ p) ∧ GoodR l := by
  intro n
  induction n with
  | zero =>
    intro k p _ _ hp l
    rw [dfs_zero, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨[], rfl, rfl⟩, hp⟩
    · rintro ⟨⟨q, hq, rfl⟩, _⟩
      rw [List.length_eq_zero_iff.1 hq]
      rfl
  | succ n ih =>
    intro k p hkn hpk hp l
    have hk : k < 16 := by omega
    rw [dfs_succ, List.mem_flatMap]
    constructor
    · rintro ⟨o, ho, hl⟩
      rw [mem_bif] at hl
      obtain ⟨hm, hl⟩ := hl
      have hc : Child k p (base k p + o) := (child_iff hk p _).1 ⟨o, ho, hm, rfl⟩
      have hg : GoodR ((base k p + o) :: p) := ⟨by rw [hpk]; exact hc, hp⟩
      obtain ⟨⟨q, hq, rfl⟩, hl⟩ :=
        (ih (k + 1) ((base k p + o) :: p) (by omega) (by simp [hpk]) hg l).1 hl
      exact ⟨⟨q ++ [base k p + o], by simp [hq], by simp⟩, hl⟩
    · rintro ⟨⟨q, hq, rfl⟩, hl⟩
      have hne : q ≠ [] := by
        rintro rfl
        simp at hq
      obtain ⟨q₀, a, rfl⟩ : ∃ (q₀ : List ℕ) (a : ℕ), q = q₀ ++ [a] :=
        ⟨q.dropLast, q.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      rw [List.append_assoc, List.singleton_append] at hl ⊢
      have hg : GoodR (a :: p) := goodR_append q₀ _ hl
      have hc : Child k p a := by
        have := hg.1
        rwa [hpk] at this
      obtain ⟨o, ho, hm, rfl⟩ := (child_iff hk p a).2 hc
      refine ⟨o, ho, mem_bif.2 ⟨hm, ?_⟩⟩
      exact (ih (k + 1) _ (by omega) (by simp [hpk]) hg _).2
        ⟨⟨q₀, by simpa using hq, rfl⟩, hl⟩

theorem dfs_shape : ∀ n k (p : List ℕ) u l, l ∈ dfs n k p u →
    ∃ q : List ℕ, q.length = n ∧ l = q ++ p := by
  intro n
  induction n with
  | zero =>
    intro k p u l h
    rw [dfs_zero, List.mem_singleton] at h
    exact ⟨[], rfl, h⟩
  | succ n ih =>
    intro k p u l h
    rw [dfs_succ, List.mem_flatMap] at h
    obtain ⟨o, _, h⟩ := h
    rw [mem_bif] at h
    obtain ⟨q, hq, rfl⟩ := ih _ _ _ _ h.2
    exact ⟨q ++ [base k p + o], by simp [hq], by simp⟩

theorem dfs_nodup : ∀ n k (p : List ℕ) u, (dfs n k p u).Nodup := by
  intro n
  induction n with
  | zero =>
    intro k p u
    rw [dfs_zero]
    exact List.nodup_singleton p
  | succ n ih =>
    intro k p u
    rw [dfs_succ, List.nodup_flatMap]
    refine ⟨fun o _ => ?_, (offs_nodup k).pairwise_of_forall_ne fun o _ o' _ hne => ?_⟩
    · cases bit u (base k p + o)
      · exact ih _ _ _
      · exact List.nodup_nil
    · intro l h1 h2
      rw [mem_bif] at h1 h2
      obtain ⟨q, hq, rfl⟩ := dfs_shape _ _ _ _ _ h1.2
      obtain ⟨q', hq', h⟩ := dfs_shape _ _ _ _ _ h2.2
      have := (List.append_inj h (by rw [hq, hq'])).2
      simp only [List.cons.injEq, Nat.add_left_cancel_iff, and_true] at this
      exact hne this

theorem split : ∀ n m k (p : List ℕ) u,
    dfs (n + m) k p u = (front n k p u).flatMap fun q => dfs m (k + n) q.1 q.2 := by
  intro n
  induction n with
  | zero =>
    intro m k p u
    simp [front_zero]
  | succ n ih =>
    intro m k p u
    rw [Nat.add_right_comm, dfs_succ, front_succ, List.flatMap_assoc]
    congr 1
    funext o
    cases bit u (base k p + o)
    · simp only [cond_false]
      rw [ih]
      congr 1
      funext q
      rw [show k + 1 + n = k + (n + 1) by omega]
    · simp

/-! ## Counting the search -/

/-- All valid code lists (cell 15 first). -/
noncomputable def sols : List (List ℕ) := dfs 16 0 [] 0

/-- The length of `dfs`, computed without building the lists, with primitive operations. -/
noncomputable def cnt (n : ℕ) : ℕ → List ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → ℕ → ℕ) (fun _ _ _ => 1)
    (fun _ ih k p u => List.foldr (fun o acc => Nat.add acc
      (bif bit u (Nat.add (base k p) o) then 0
      else ih (Nat.succ k) (Nat.add (base k p) o :: p)
        (Nat.lor u (Nat.shiftLeft 1 (Nat.add (base k p) o))))) 0 (offs k)) n

theorem cnt_succ (n k : ℕ) (p : List ℕ) (u : ℕ) :
    cnt (n + 1) k p u = List.foldr (fun o acc => acc +
      (bif bit u (base k p + o) then 0
      else cnt n (k + 1) ((base k p + o) :: p) (u ||| 1 <<< (base k p + o)))) 0 (offs k) := rfl

theorem length_flatMap_foldr (F : ℕ → List (List ℕ)) (G : ℕ → ℕ)
    (hFG : ∀ o, (F o).length = G o) :
    ∀ l : List ℕ, (l.flatMap F).length = List.foldr (fun o acc => acc + G o) 0 l
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, List.foldr_cons, hFG a,
      length_flatMap_foldr F G hFG l, Nat.add_comm]

theorem cnt_eq : ∀ n k (p : List ℕ) u, cnt n k p u = (dfs n k p u).length := by
  intro n
  induction n with
  | zero => intro k p u; rfl
  | succ n ih =>
    intro k p u
    rw [cnt_succ, dfs_succ]
    refine (length_flatMap_foldr _ _ (fun o => ?_) _).symm
    cases bit u (base k p + o)
    · exact (ih _ _ _).symm
    · rfl

/-- The number of completions of each of the 196 fillings of the first 5 cells. -/
noncomputable def lens : List ℕ := (front 5 0 [] 0).map fun q => cnt 11 5 q.1 q.2

/-- The sum of the `i`-th block of 10 entries of `lens`. -/
noncomputable def chunk (i : ℕ) : ℕ := ((lens.drop (10 * i)).take 10).sum

theorem sols_length_eq : sols.length = lens.sum := by
  have h := split 5 11 0 [] 0
  rw [sols, show (16 : ℕ) = 5 + 11 from rfl, h, List.length_flatMap, lens]
  simp only [cnt_eq]

theorem sum_chunks (c : ℕ) : ∀ (N : ℕ) (L : List ℕ), L.length ≤ c * N →
    L.sum = ∑ i ∈ Finset.range N, ((L.drop (c * i)).take c).sum := by
  intro N
  induction N with
  | zero =>
    intro L hL
    have h0 : L = [] := List.length_eq_zero_iff.1 (by simpa using hL)
    subst h0
    simp
  | succ N ih =>
    intro L hL
    have hd : (L.drop c).length ≤ c * N := by
      rw [List.length_drop]
      rw [Nat.mul_succ] at hL
      omega
    have h1 : (L.drop c).sum = ∑ i ∈ Finset.range N, ((L.drop (c * (i + 1))).take c).sum := by
      rw [ih (L.drop c) hd]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.drop_drop, show c + c * i = c * (i + 1) by ring]
    rw [Finset.sum_range_succ', ← h1, Nat.mul_zero, List.drop_zero, add_comm,
      List.sum_take_add_sum_drop]

theorem lens_length : lens.length ≤ 10 * 20 := by decide +kernel

theorem chunk0 : chunk 0 = 49 := by decide +kernel
theorem chunk1 : chunk 1 = 29 := by decide +kernel
theorem chunk2 : chunk 2 = 45 := by decide +kernel
theorem chunk3 : chunk 3 = 53 := by decide +kernel
theorem chunk4 : chunk 4 = 39 := by decide +kernel
theorem chunk5 : chunk 5 = 69 := by decide +kernel
theorem chunk6 : chunk 6 = 10 := by decide +kernel
theorem chunk7 : chunk 7 = 23 := by decide +kernel
theorem chunk8 : chunk 8 = 13 := by decide +kernel
theorem chunk9 : chunk 9 = 21 := by decide +kernel
theorem chunk10 : chunk 10 = 27 := by decide +kernel
theorem chunk11 : chunk 11 = 39 := by decide +kernel
theorem chunk12 : chunk 12 = 52 := by decide +kernel
theorem chunk13 : chunk 13 = 13 := by decide +kernel
theorem chunk14 : chunk 14 = 16 := by decide +kernel
theorem chunk15 : chunk 15 = 36 := by decide +kernel
theorem chunk16 : chunk 16 = 10 := by decide +kernel
theorem chunk17 : chunk 17 = 21 := by decide +kernel
theorem chunk18 : chunk 18 = 23 := by decide +kernel
theorem chunk19 : chunk 19 = 64 := by decide +kernel

theorem sols_length : sols.length = 652 := by
  rw [sols_length_eq, sum_chunks 10 20 lens lens_length]
  change ∑ i ∈ Finset.range 20, chunk i = 652
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chunk0, chunk1, chunk2, chunk3,
    chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14,
    chunk15, chunk16, chunk17, chunk18, chunk19]

theorem sols_nodup : sols.Nodup := dfs_nodup _ _ _ _

theorem mem_sols (l : List ℕ) : l ∈ sols ↔ l.length = 16 ∧ GoodR l := by
  have h := mem_dfs 16 0 [] rfl rfl trivial l
  change l ∈ dfs 16 0 [] (maskOf []) ↔ _
  rw [h]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hg⟩
    exact ⟨by simpa using hq, hg⟩
  · rintro ⟨hl, hg⟩
    exact ⟨⟨l, hl, by simp⟩, hg⟩

/-! ## Code lists of arrangements -/

/-- The list `c (n - 1), …, c 0`. -/
def revL (c : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => c n :: revL c n

theorem length_revL (c : ℕ → ℕ) : ∀ n, (revL c n).length = n
  | 0 => rfl
  | n + 1 => by simp [revL, length_revL c n]

theorem look_revL (c : ℕ → ℕ) : ∀ n i, i < n → look (revL c n) i = c (n - 1 - i)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
    rw [revL, look_zero]
    congr 1
  | n + 1, i + 1, h => by
    rw [revL, look_succ, look_revL c n i (by omega)]
    congr 1
    omega

theorem mem_revL (c : ℕ → ℕ) : ∀ n a, a ∈ revL c n ↔ ∃ j < n, c j = a
  | 0, a => by simp [revL]
  | n + 1, a => by
    rw [revL, List.mem_cons, mem_revL c n a]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl rfl

theorem revL_congr (c c' : ℕ → ℕ) : ∀ n, (∀ j < n, c j = c' j) → revL c n = revL c' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [revL, revL, h n (by omega), revL_congr c c' n fun j hj => h j (by omega)]

theorem revL_inj (c c' : ℕ → ℕ) : ∀ n, revL c n = revL c' n → ∀ j < n, c j = c' j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, h, j, hj => by
    rw [revL, revL, List.cons.injEq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact revL_inj c c' n h.2 j hj
    · exact h.1

theorem eq_revL : ∀ l : List ℕ, l = revL (fun j => look l (l.length - 1 - j)) l.length
  | [] => rfl
  | a :: l => by
    have h := eq_revL l
    rw [List.length_cons, revL, Nat.add_sub_cancel, Nat.sub_self, look_zero]
    congr 1
    refine h.trans (revL_congr _ _ _ fun j hj => ?_)
    rw [show l.length - j = (l.length - 1 - j) + 1 by omega, look_succ]

theorem goodR_revL (c : ℕ → ℕ) : ∀ n, GoodR (revL c n) ↔ ∀ k < n, Child k (revL c k) (c k)
  | 0 => by simp [revL, GoodR]
  | n + 1 => by
    rw [revL, GoodR, length_revL, goodR_revL c n]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h2 k hk
      · exact h1
    · intro h
      exact ⟨h n (by omega), fun k hk => h k (by omega)⟩

theorem EB_congr {k a : ℕ} {bl bl' bt bt' : Bool} (h1 : k % 4 ≠ 0 → bl = bl')
    (h2 : 4 ≤ k → bt = bt') (h : EB k a bl bt) : EB k a bl' bt' := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  refine ⟨e1.trans ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩,
    e2.trans ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩, e3, e4⟩
  · rw [← h2 h]; exact h'
  · rw [h2 h]; exact h'
  · rw [← h1 h]; exact h'
  · rw [h1 h]; exact h'

theorem child_revL (c : ℕ → ℕ) (k : ℕ) :
    Child k (revL c k) (c k) ↔ c k < 16 ∧ (∀ j < k, c j ≠ c k) ∧
      EB k (c k) (bit (c (k - 1)) 1) (bit (c (k - 4)) 2) := by
  have e1 : k % 4 ≠ 0 → bit (look (revL c k) 0) 1 = bit (c (k - 1)) 1 := by
    intro hk
    rw [look_revL c k 0 (by omega), Nat.sub_zero]
  have e2 : 4 ≤ k → bit (look (revL c k) 3) 2 = bit (c (k - 4)) 2 := by
    intro hk
    rw [look_revL c k 3 (by omega), show k - 1 - 3 = k - 4 by omega]
  unfold Child
  rw [mem_revL]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j hj e => h2 ⟨j, hj, e⟩, EB_congr e1 e2 h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun ⟨j, hj, e⟩ => h2 j hj e, EB_congr (fun h => (e1 h).symm)
      (fun h => (e2 h).symm) h3⟩

/-- The code of the tile on cell `j`. -/
def codes (P : Fin 4 × Fin 4 → Fin 4 → Bool) (j : ℕ) : ℕ := enc (P (cellOf j))

/-- The code list of an arrangement, cell 15 first. -/
def ofP (P : Fin 4 × Fin 4 → Fin 4 → Bool) : List ℕ := revL (codes P) 16

theorem eb_iff (P : Fin 4 × Fin 4 → Fin 4 → Bool) (k : ℕ) :
    EB k (codes P k) (bit (codes P (k - 1)) 1) (bit (codes P (k - 4)) 2) ↔ EP P k := by
  simp only [EB, EP, codes, tb0, tb1, tb2, tb3]

theorem bij_iff_inj (P : Fin 4 × Fin 4 → Fin 4 → Bool) :
    Function.Bijective P ↔ Function.Injective P := by
  rw [Fintype.bijective_iff_injective_and_card]
  simp

theorem inj_iff (P : Fin 4 × Fin 4 → Fin 4 → Bool) :
    Function.Injective P ↔ ∀ k < 16, ∀ j < k, codes P j ≠ codes P k := by
  constructor
  · intro hP k hk j hj e
    have h := congrArg idx (hP (enc_inj e))
    rw [idx_cellOf j (by omega), idx_cellOf k hk] at h
    omega
  · intro h x y hxy
    have e : codes P (idx x) = codes P (idx y) := by
      simp only [codes, cellOf_idx, hxy]
    rcases lt_trichotomy (idx x) (idx y) with hlt | heq | hgt
    · exact absurd e (h _ (idx_lt y) _ hlt)
    · rw [← cellOf_idx x, ← cellOf_idx y, heq]
    · exact absurd e.symm (h _ (idx_lt x) _ hgt)

/-- The predicate of the statement. -/
def Valid (P : Fin 4 × Fin 4 → Fin 4 → Bool) : Prop := Function.Bijective P ∧ Match P

theorem valid_iff (P : Fin 4 × Fin 4 → Fin 4 → Bool) : Valid P ↔ ofP P ∈ sols := by
  rw [mem_sols, ofP, length_revL, goodR_revL]
  simp only [child_revL, eb_iff]
  rw [Valid, bij_iff_inj, inj_iff, match_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨trivial, fun k hk => ⟨enc_lt _, h1 k hk, h2 k hk⟩⟩
  · rintro ⟨-, h⟩
    exact ⟨fun k hk => (h k hk).2.1, fun k hk => (h k hk).2.2⟩

theorem ofP_inj {P Q : Fin 4 × Fin 4 → Fin 4 → Bool} (h : ofP P = ofP Q) : P = Q := by
  funext x
  have := revL_inj _ _ 16 h (idx x) (idx_lt x)
  simp only [codes, cellOf_idx] at this
  exact enc_inj this

theorem ofP_surj (l : List ℕ) (hl : l ∈ sols) : ∃ P, ofP P = l := by
  obtain ⟨h16, hg⟩ := (mem_sols l).1 hl
  have hl' := eq_revL l
  rw [h16] at hl'
  set f : ℕ → ℕ := fun j => look l (16 - 1 - j) with hf
  have hlt : ∀ k < 16, f k < 16 := by
    rw [hl', goodR_revL] at hg
    exact fun k hk => (hg k hk).1
  refine ⟨fun x => dec (f (idx x)), ?_⟩
  rw [ofP, hl']
  refine revL_congr _ _ _ fun j hj => ?_
  simp only [codes]
  rw [idx_cellOf j hj, enc_dec _ (hlt j hj)]

theorem main_count : Nat.card {P : Fin 4 × Fin 4 → Fin 4 → Bool // Valid P} = 652 := by
  have e : {P : Fin 4 × Fin 4 → Fin 4 → Bool // Valid P} ≃ {l : List ℕ // l ∈ sols} :=
    Equiv.ofBijective (fun P => ⟨ofP P.1, (valid_iff P.1).1 P.2⟩)
      ⟨fun P Q h => Subtype.ext (ofP_inj (congrArg Subtype.val h)), fun l => by
        obtain ⟨P, hP⟩ := ofP_surj l.1 l.2
        exact ⟨⟨P, (valid_iff P).2 (hP ▸ l.2)⟩, Subtype.ext hP⟩⟩
  have e2 : {l : List ℕ // l ∈ sols} ≃ {l : List ℕ // l ∈ sols.toFinset} :=
    Equiv.subtypeEquivRight fun l => List.mem_toFinset.symm
  rw [Nat.card_congr (e.trans e2), Nat.card_eq_finsetCard, List.toFinset_card_of_nodup sols_nodup,
    sols_length]

end MO159600Proof

theorem OMA.solution : type_of% @OMA.S_mo_159600.main := MO159600Proof.main_count
