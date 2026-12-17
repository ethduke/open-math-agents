import ShapeCancel
namespace Ryser13.Replay
open Finset Orbit Check13
variable {S : Sub} {a : I}

theorem peel (h : a ∈ S) :
    S.toList.Perm (a :: (S.erase a).toList) := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _)
    (List.nodup_cons.mpr ⟨by simp,nodup_toList _⟩)).mpr
  intro b
  simp only [List.mem_cons,mem_toList,mem_erase]
  grind

theorem sumSplit (h : a ∈ S) (f : Sub → ℤ) :
    (∑ T ∈ chooseUpTo S 6, f T) =
    (∑ T ∈ chooseUpTo (S.erase a) 6, f T) +
    ∑ T ∈ chooseUpTo (S.erase a) 6, if T.card < 6 then f (insert a T) else 0 := by
  rw [← sum_filter_add_sum_filter_not (chooseUpTo S 6) (fun T => a ∉ T),← sum_filter]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext T
    simp [subset_erase,and_comm,and_assoc]
  · symm
    refine sum_bij' (fun T _ => insert a T) (fun T _ => T.erase a) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T hT
      simp only [mem_filter,choose_mem,subset_erase] at hT ⊢
      rw [card_insert_of_notMem (by tauto)]
      exact ⟨⟨insert_subset h (by tauto),by omega⟩,by simp⟩
    · intro T hT
      simp only [mem_filter,choose_mem,not_not] at hT ⊢
      rw [card_erase_of_mem hT.2]
      exact ⟨⟨erase_subset_erase _ hT.1.1,by omega⟩,by omega⟩
    · intro T hT
      exact erase_insert (fun e => notMem_erase a S ((choose_mem.mp (mem_filter.mp hT).1).1 e))
    · intro T hT
      exact insert_erase (not_not.mp (mem_filter.mp hT).2)

theorem sumShort (r : List Masks) (f : Masks → ℤ) :
    ((r.filter (fun t => t.length < 6)).map f).sum =
    (r.map (fun t => if t.length < 6 then f t else 0)).sum := by
  induction r with
  | nil => rfl
  | cons a r ih => by_cases h : a.length < 6 <;> simp [h,ih]

theorem subset_sum {r : Masks} {c : I → ℕ} (p : r.Perm (S.toList.map c))
    (f : Masks → ℤ) (g : Sub → ℤ)
    (h : ∀ T ⊆ S, ∀ t : Masks, t.Perm (T.toList.map c) → f t = g T) :
    ((subsets r).map f).sum = ∑ T ∈ chooseUpTo S 6, g T := by
  induction r generalizing S f g with
  | nil =>
    have e : S = ∅ := card_eq_zero.mp (by simpa using p.length_eq.symm)
    subst S
    simpa [subsets,chooseUpTo,sum_filter] using h ∅ (Subset.refl _) [] (by simp)
  | cons x r ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (p.mem_iff.mp List.mem_cons_self)
    have ha' := mem_toList.mp ha
    have q := (p.trans ((peel ha').map c)).cons_inv
    rw [subsets,List.map_append,List.sum_append,List.map_map,sumShort,sumSplit ha']
    congr 1
    · exact ih q f g (fun T ht => h T (ht.trans (erase_subset _ _)))
    · apply ih q
      intro T ht t pt
      have ne : a ∉ T := fun e => notMem_erase _ _ (ht e)
      have le : t.length = T.card := by simpa using pt.length_eq
      simp only [le,Function.comp_apply]
      split
      · apply h _ (insert_subset ha' (ht.trans (erase_subset _ _)))
        have e := peel (mem_insert_self a T)
        rw [erase_insert ne] at e
        exact (pt.cons _).trans (e.map c).symm
      · rfl
