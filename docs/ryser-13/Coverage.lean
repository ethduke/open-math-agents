import Orbit
namespace Ryser13.Orbit

variable {a b n k : Nat} {r s u v : Masks}

theorem skip : v ∈ grow b r n → a :: v ∈ grow b (a :: r) n := by
  cases n with
  | zero =>
    cases r <;> simp [grow]
  | succ n =>
    intro h
    rw [grow, if_neg (Nat.succ_ne_zero n)]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v,h,rfl⟩)

theorem take (h : pop a < 4) (hv : v ∈ grow b r n) :
    (a+b) :: v ∈ grow b (a :: r) (n+1) := by
  rw [grow, if_neg (Nat.succ_ne_zero n), if_pos h]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩)

theorem split (hv : v ∈ grow b (a::r) n) :
    (∃ t ∈ grow b r n, v = a :: t) ∨
    (∃ m t, n = m+1 ∧ pop a < 4 ∧ t ∈ grow b r m ∧ v = (a+b) :: t) := by
  cases n with
  | zero =>
    simp [grow] at hv
    subst v
    left
    exact ⟨r,by cases r <;> simp [grow],rfl⟩
  | succ n =>
    rw [grow,if_neg (Nat.succ_ne_zero n)] at hv
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact .inl ⟨t,ht,rfl⟩
    · split at h
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        exact .inr ⟨n,t,rfl,by assumption,ht,rfl⟩
      · contradiction

theorem reorder (p : r.Perm s) (hv : v ∈ grow b r n) :
    ∃ w ∈ grow b s n, v.Perm w := by
  induction p generalizing v n with
  | nil => exact ⟨v,hv,.refl _⟩
  | cons x p ih =>
    rcases split hv with ⟨t,ht,rfl⟩ | ⟨m,t,rfl,hx,ht,rfl⟩
    · obtain ⟨w,hw,h⟩ := ih ht
      exact ⟨_,skip hw,h.cons x⟩
    · obtain ⟨w,hw,h⟩ := ih ht
      exact ⟨_,take hx hw,h.cons _⟩
  | swap x y r =>
    rcases split hv with ⟨t,ht,rfl⟩ | ⟨m,t,rfl,hy,ht,rfl⟩
    · rcases split ht with ⟨z,hz,rfl⟩ | ⟨l,z,rfl,hx,hz,rfl⟩
      · exact ⟨_,skip (skip hz),.swap _ _ _⟩
      · exact ⟨_,take hx (skip hz),.swap _ _ _⟩
    · rcases split ht with ⟨z,hz,rfl⟩ | ⟨l,z,rfl,hx,hz,rfl⟩
      · exact ⟨_,skip (take hy hz),.swap _ _ _⟩
      · exact ⟨_,take hx (take hy hz),.swap _ _ _⟩
  | trans _ _ ih jh =>
    obtain ⟨w,hw,h⟩ := ih hv
    obtain ⟨z,hz,g⟩ := jh hw
    exact ⟨z,hz,h.trans g⟩

theorem candidate {parents : List Masks} (hr : r ∈ parents) (hv : v ∈ grow (2^k) r 4) :
    (v.insertionSort (· ≤ ·)) ∈ candidates k parents := by
  apply List.mem_flatMap.mpr
  exact ⟨r,hr,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩

def bounded (k : Nat) (r : Masks) := ∀ x ∈ r, x < 2^k

def test (k : Nat) :=
  (List.range k).permutations'.all fun p => (List.range (2^k)).all fun x =>
    image p x < 2^k && pop (image p x) == pop x &&
    image (p ++ [k]) x == image p x &&
    image (p ++ [k]) (x + 2^k) == image p x + 2^k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem small : (List.range 5).all test = true := by decide +kernel

theorem relabel {p : Masks} (hk : k < 5) (hp : p.Perm (List.range k))
    (hx : a < 2^k) :
    image p a < 2^k ∧ pop (image p a) = pop a ∧
    image (p ++ [k]) a = image p a ∧
    image (p ++ [k]) (a + 2^k) = image p a + 2^k := by
  have t := List.all_eq_true.mp small k (List.mem_range.mpr hk)
  unfold test at t
  have h := List.all_eq_true.mp (List.all_eq_true.mp t p (List.mem_permutations'.mpr hp))
    a (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem mapped {p : Masks} (hk : k < 5) (hp : p.Perm (List.range k))
    (hr : bounded k r) (hv : v ∈ grow (2^k) r n) :
    v.map (image (p ++ [k])) ∈ grow (2^k) (r.map (image p)) n := by
  induction r generalizing n v with
  | nil =>
    cases n <;> simp [grow] at hv ⊢
    simp [hv]
  | cons x r ih =>
    have hx := relabel hk hp (hr x (by simp))
    have ht : bounded k r := fun a ha => hr a (by simp [ha])
    rcases split hv with ⟨t,h,rfl⟩ | ⟨m,t,rfl,hy,h,rfl⟩
    · simp only [List.map_cons,hx.2.2.1]
      exact skip (ih ht h)
    · simp only [List.map_cons,hx.2.2.2]
      exact take (by rw [hx.2.1]; exact hy) (ih ht h)

theorem next_bound (hr : bounded k r) (hv : v ∈ grow (2^k) r n) : bounded (k+1) v := by
  induction r generalizing n v with
  | nil =>
    cases n <;> simp [grow] at hv
    simp [bounded,hv]
  | cons x r ih =>
    have hx := hr x (by simp)
    have ht : bounded k r := fun a ha => hr a (by simp [ha])
    rcases split hv with ⟨t,h,rfl⟩ | ⟨m,t,rfl,hy,h,rfl⟩
    all_goals
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [Nat.pow_succ]; omega
      · exact ih ht h a ha

-- The relation allows a sequence of row permutations and column permutations.
inductive Related (k : Nat) : Masks → Masks → Prop
  | rows {r s : Masks} : r.Perm s → Related k r s
  | cols (r p : Masks) : p.Perm (List.range k) → Related k r (r.map (image p))
  | trans {r s t : Masks} : Related k r s → Related k s t → Related k r t

theorem preserved (hk : k < 5) (hr : bounded k r) (e : Related k r s) : bounded k s := by
  induction e with
  | rows h => exact fun x hx => hr x (h.mem_iff.mpr hx)
  | cols r p hp =>
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (relabel hk hp (hr y hy)).1
  | trans _ _ h g => exact g (h hr)

theorem lift (hk : k < 5) (hr : bounded k r) (e : Related k r s)
    (hv : v ∈ grow (2^k) r n) : ∃ w ∈ grow (2^k) s n, Related (k+1) v w := by
  induction e generalizing v with
  | rows h =>
    obtain ⟨w,hw,p⟩ := reorder h hv
    exact ⟨w,hw,.rows p⟩
  | cols r p hp =>
    refine ⟨_,mapped hk hp hr hv,.cols _ _ ?_⟩
    rw [List.range_succ]
    exact hp.append_right _
  | trans h _ ih jh =>
    obtain ⟨w,hw,ew⟩ := ih hr hv
    obtain ⟨z,hz,ez⟩ := jh (preserved hk hr h) hw
    exact ⟨z,hz,ew.trans ez⟩

theorem best_related (hr : bounded k r) : Related k r (best (tables k) r) := by
  have tr (t : Array Nat) (ht : t ∈ tables k) : Related k r (transform t r) := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    unfold transform
    apply Related.trans (.cols r p (List.mem_permutations'.mp hp))
    apply Related.rows
    apply List.Perm.trans _ (List.perm_insertionSort _ _).symm
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro x hx
    simp [List.getElem?_range (hr x hx)]
  have aux (ts : List (Array Nat)) (ht : ∀ t ∈ ts, t ∈ tables k)
      (a : Masks) (ha : Related k r a) :
      Related k r (ts.foldl (fun z p => let y := transform p r; if y.lex z then y else z) a) := by
    induction ts generalizing a with
    | nil => exact ha
    | cons t l ih =>
      rw [List.foldl_cons]
      apply ih (fun p hp => ht p (by simp [hp]))
      dsimp only
      split
      · exact tr t (ht t (by simp))
      · exact ha
  exact aux _ (fun _ h => h) _ (.rows (List.perm_insertionSort _ _).symm)

-- A raw history keeps all 13 row labels. It never sorts or removes duplicates.
inductive Raw : Nat → Masks → Prop
  | empty : Raw 0 (List.replicate 13 0)
  | add {k : Nat} {r v : Masks} : Raw k r → v ∈ grow (2^k) r 4 → Raw (k+1) v

theorem coverage (hk : k ≤ 5) (h : Raw k r) :
    bounded k r ∧ ∃ s ∈ level k, Related k r s := by
  induction h with
  | empty =>
    exact ⟨by simp [bounded],_,by simp [level],.rows (.refl _)⟩
  | @add k r v _ hv ih =>
    obtain ⟨hr,s,hs,e⟩ := ih (by omega)
    obtain ⟨w,hw,q⟩ := lift hk hr e hv
    have bw := next_bound (preserved hk hr e) hw
    have sorted : bounded (k+1) (w.insertionSort (· ≤ ·)) :=
      fun x hx => bw x ((List.perm_insertionSort _ _).mem_iff.mp hx)
    refine ⟨next_bound hr hv,best (tables (k+1)) (w.insertionSort (· ≤ ·)),?_,
      (q.trans (.rows (List.perm_insertionSort _ _).symm)).trans (best_related sorted)⟩
    rw [level,reduce,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem]
    exact List.mem_map.mpr ⟨_,candidate hs hw,rfl⟩

end Ryser13.Orbit
#print axioms Ryser13.Orbit.coverage
