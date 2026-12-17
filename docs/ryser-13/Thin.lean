import Canon
namespace Ryser13.Replay
open Orbit
def thin : Masks → ℕ → List Masks
  | [], n => if n = 0 then [[]] else []
  | a::r, n =>
    (thin r n).map (a :: ·) ++
    if n = 0 ∨ 4 ≤ pop a then [] else
      ((thin r (n-1)).filter (fun t => t.head? != some a)).map ((a+16) :: ·)

variable {a n : ℕ} {r v : Masks}
theorem thin_skip (h : v ∈ thin r n) : a::v ∈ thin (a::r) n := by
  rw [thin]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨v,h,rfl⟩)

theorem promote (ha : a < 16) (he : pop a < 4) (h : v ∈ thin r n) :
    ∃ w ∈ thin (a::r) (n+1), ((a+16)::v).Perm w := by
  induction r generalizing v with
  | nil =>
    simp [thin] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨[a+16],by simp [thin,show ¬4 ≤ pop a by omega],.refl _⟩
  | cons b l ih =>
    by_cases q : v.head? = some a
    · rw [thin] at h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        simp only [List.head?_cons,Option.some.injEq] at q
        subst b
        obtain ⟨w,hw,p⟩ := ih ht
        exact ⟨a::w,thin_skip hw,(List.Perm.swap _ _ _).trans (p.cons _)⟩
      · split at h
        · simp at h
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
        simp only [List.head?_cons,Option.some.injEq] at q
        omega
    · refine ⟨_,?_,.refl _⟩
      rw [thin,if_neg (by omega)]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨h,by simpa⟩,rfl⟩)

theorem thin_cover (hr : bounded 4 r) (h : v ∈ grow 16 r n) :
    ∃ w ∈ thin r n, v.Perm w := by
  induction r generalizing v n with
  | nil => exact ⟨v,by simpa [thin,grow] using h,.refl _⟩
  | cons a r ih =>
    have hr' : bounded 4 r := fun x hx => hr x (by simp [hx])
    rcases Orbit.split h with ⟨t,ht,rfl⟩|⟨m,t,rfl,he,ht,rfl⟩
    · obtain ⟨w,hw,p⟩ := ih hr' ht
      exact ⟨_,thin_skip hw,p.cons _⟩
    · obtain ⟨w,hw,p⟩ := ih hr' ht
      obtain ⟨z,hz,e⟩ := promote (hr a (by simp)) he hw
      exact ⟨z,hz,(p.cons _).trans e⟩

theorem thin_sound (h : v ∈ thin r n) : v ∈ grow 16 r n := by
  induction r generalizing n v with
  | nil => simpa [thin,grow] using h
  | cons a r ih =>
    rw [thin] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact skip (ih ht)
    · split at h
      · simp at h
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        have q := ih (List.mem_filter.mp ht).1
        cases n
        · omega
        · exact Orbit.take (by omega) q
