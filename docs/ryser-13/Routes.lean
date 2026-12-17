import FiveRows
import Thin
namespace Ryser13.Replay
open Orbit Check13 Lean Elab Command

def perm5 (n : ℕ) := (List.range 5).permutations'[n%120]?.getD []
noncomputable def hit (r : Masks) (n : ℕ) : Bool :=
  n/120 < 5421 && transform (table 5 (perm5 n)) r == row5 (n/120)

noncomputable def route : List Masks → Masks → Bool
  | [], [] => true
  | r::rs, n::ns => hit r n && route rs ns
  | _, _ => false

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000
theorem perm5_ok (n : ℕ) : (perm5 n).Perm (List.range 5) := by
  have h : (List.range 5).permutations'.length = 120 := by decide +kernel
  have g : n%120 < (List.range 5).permutations'.length := by omega
  rw [perm5,List.getElem?_eq_getElem g,Option.getD_some]
  exact List.mem_permutations'.mp (List.getElem_mem _)

theorem route_ok {l : List Masks} {ns r : Masks} (e : route l ns = true) (h : r ∈ l)
    (b : bounded 5 r) : ∃ i < 5421, Related 5 r (row5 i) := by
  induction l generalizing ns with
  | nil => simp at h
  | cons a l ih =>
    cases ns with
    | nil => simp [route] at e
    | cons n ns =>
      rw [route,Bool.and_eq_true] at e
      rcases List.mem_cons.mp h with h|h
      · subst a
        have t := e.1
        simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
        refine ⟨n/120,t.1,?_⟩
        rw [← t.2]
        apply Related.trans (.cols _ _ (perm5_ok n))
        apply Related.rows
        unfold transform
        apply List.Perm.trans _ (List.perm_insertionSort _ _).symm
        apply List.Perm.of_eq
        apply List.map_congr_left
        intro x hx
        simp [table,List.getElem?_range (show x < 32 from b x hx)]
      · exact ih e.2 h
elab "hintPaths " i:num : term => do
  let l ← hintLines
  return toExpr (readLine5 l[5421+i.getNat]!)
noncomputable def kids5 (i : ℕ) := (thin rows4[i]! 4).map ordered
elab "checkPaths " a:num " to " b:num : command => do
  for i in [a.getNat:b.getNat+1] do
    let name := mkIdent (.mkSimple s!"route5_{i}")
    let ns := mkIdent (.mkSimple s!"path5_{i}")
    let n := Syntax.mkNumLit (toString i)
    elabCommand (← `(noncomputable def $ns : Masks := hintPaths $n))
    elabCommand (← `(theorem $name : route (kids5 $n) $ns = true := by decide +kernel))
