import AnyShape
import Routes
import Merge4
namespace Ryser13.Replay
open Orbit Check13 Lean Elab Command
set_option maxRecDepth 42000
set_option maxHeartbeats 12000000

theorem child_length {r t : Masks} {n : ℕ} (h : t ∈ grow 16 r n) :
    t.length = r.length := by
  induction r generalizing t n with
  | nil =>
    simp [grow] at h
    rw [h.2]
  | cons a r ih =>
    rcases Orbit.split h with ⟨u,hu,rfl⟩ | ⟨m,u,_,_,hu,rfl⟩ <;>
      simp only [List.length_cons,ih hu]

theorem parent_props {i : ℕ} (hi : i < 326) :
    bounded 4 rows4[i]! ∧ rows4[i]!.length = 13 := by
  have e : rows4.all (fun u => u.length == 13 && u.all (· < 16)) = true := by decide +kernel
  have len : rows4.length = 326 := by decide +kernel
  have a : rows4[i]! ∈ rows4 := by
    rw [getElem!_pos rows4 i (by omega)]
    exact List.getElem_mem _
  have p := List.all_eq_true.mp e _ a
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at p
  exact ⟨p.2,p.1⟩

theorem child_props {i : ℕ} (hi : i < 326) {r : Masks} (h : r ∈ kids5 i) :
    bounded 5 r ∧ r.length = 13 := by
  have p := parent_props hi
  obtain ⟨v,ht,rfl⟩ := List.mem_map.mp h
  have hv := thin_sound ht
  have perm := List.perm_insertionSort (· ≤ ·) v
  exact ⟨fun x hx => next_bound (k := 4) p.1 hv x (perm.mem_iff.mp hx),
    perm.length_eq.trans ((child_length hv).trans p.2)⟩

theorem index_parent {t : Masks} (ht : t ∈ candidates 4 rows4) :
    ∃ i < 326, t ∈ kids5 i := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have len : rows4.length = 326 := by decide +kernel
  have g : i < 326 := by omega
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
  have hr := (parent_props g).1
  rw [getElem!_pos rows4 i hi] at hr
  obtain ⟨w,hw,e⟩ := thin_cover hr hv
  refine ⟨i,g,?_⟩
  rw [kids5,getElem!_pos rows4 i hi]
  exact List.mem_map.mpr ⟨w,hw,order_perm e.symm⟩

theorem member_fifth (r : Masks) :
    r ∈ level 5 ↔ ∃ t ∈ candidates 4 rows4, best (tables 5) t = r := by
  rw [level.eq_2,fourth,reduce,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,
    List.contains_iff_mem,List.mem_map]

def HasRoutes (n : ℕ) := ∀ i < n, ∃ ns, route (kids5 i) ns = true
def HasCosts (n : ℕ) := ∀ j < n, check5 j = true

theorem fifth_min (paths : HasRoutes 326) (costs : HasCosts 1085) :
    ((level 5).map (shape cert 5)).min? = some (ff 5) := by
  rw [List.min?_eq_some_iff]
  constructor
  · refine List.mem_map.mpr ⟨[0,0,0,0,0,0,1,3,12,23,27,28,30],?_,by decide +kernel⟩
    apply (member_fifth _).mpr
    let t : Masks := [0,0,0,0,0,0,6,14,15,16,17,27,29]
    refine ⟨t,?_,by unfold t; decide +kernel⟩
    have h : t ∈ kids5 11 := by unfold t; decide +kernel
    obtain ⟨v,hv,hv'⟩ := List.mem_map.mp h
    rw [← hv']
    exact candidate (show rows4[11]! ∈ rows4 by decide +kernel) (thin_sound hv)
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,ht,rfl⟩ := (member_fifth r).mp hr
    obtain ⟨i,hi,hh⟩ := index_parent ht
    obtain ⟨b,l⟩ := child_props hi hh
    obtain ⟨ns,hn⟩ := paths i hi
    obtain ⟨k,hk,e⟩ := route_ok hn hh b
    rw [fifth_invariant b l (best_related b) e]
    have q := List.all_eq_true.mp (costs (k/5) (by omega)) (k%5) (List.mem_range.mpr (by omega))
    simp only [show 5*(k/5)+k%5 = k by omega, Bool.or_eq_true,decide_eq_true_eq] at q
    exact q.resolve_left (by omega)

theorem startPaths : HasRoutes 0 := by intro i hi; omega
theorem startCosts : HasCosts 0 := by intro i hi; omega
theorem morePaths {i : ℕ} (e : HasRoutes i) {ns} (h : route (kids5 i) ns = true) :
    HasRoutes (i+1) := by
  intro j hj
  by_cases q : j = i
  · subst j; exact ⟨_,h⟩
  · exact e j (by omega)
theorem moreCosts {i : ℕ} (e : HasCosts i) (h : check5 i = true) : HasCosts (i+1) := by
  intro j hj
  by_cases q : j = i
  · subst j; exact h
  · exact e j (by omega)

elab "completeFifth" : command => do
  let mut p := mkIdent `startPaths
  for i in [0:326] do
    let h := mkIdent (.mkSimple s!"route5_{i}")
    let q := mkIdent (.mkSimple s!"pathsTo{i+1}")
    let j := Syntax.mkNumLit (toString (i+1))
    elabCommand (← `(theorem $q : HasRoutes $j := morePaths $p $h))
    p := q
  p := mkIdent `startCosts
  for i in [0:1085] do
    let h := mkIdent (.mkSimple s!"cost5_{i}")
    let q := mkIdent (.mkSimple s!"costsTo{i+1}")
    let j := Syntax.mkNumLit (toString (i+1))
    elabCommand (← `(theorem $q : HasCosts $j := moreCosts $p $h))
    p := q
end Ryser13.Replay
#print axioms Ryser13.Replay.fifth_min
