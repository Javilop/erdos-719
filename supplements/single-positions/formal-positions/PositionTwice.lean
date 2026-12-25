module

public import PositionShape

/-! Every old point keeps its number of uses. Each new point occurs on at most two rows. The new family has a simple edge at the same marked point. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

namespace Sharp

theorem uses_insert (h : t ∉ A) (z : α) :
    #(uses (insert t A) z) = #(uses A z) + if z ∈ t then 1 else 0 := by
  unfold uses
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun m => h (mem_filter.mp m).1)]
  rfl

theorem unused (e : z ∉ ground A) : #(uses A z) = 0 := by
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro t i
  exact e (in_ground (mem_uses.mp i).1 (mem_uses.mp i).2)

theorem Step.twice (h : Step R U x D y a b) : DoubleUse (extend R U x D y a b) := by
  intro z _
  change #(uses (insert (fork D x a) (mid R U D y b)) z) ≤ 2
  rw [uses_insert h.introduced,mid,uses_insert h.new_right]
  by_cases g : z ∈ ground (join R U x)
  · have l := h.old.critical.twice _ g
    have d := disjoint_left.mp h.free.symm (mem_insert_of_mem g)
    have f : z ≠ y := fun e => h.fresh (e ▸ g)
    have u : z = x → z ∉ U := fun e i => h.old.outside (e ▸ i)
    simp only [mem_insert] at d
    rw [join,uses_insert h.old.newRow] at l
    rw [join,uses_insert h.renamed]
    simp only [mem_insert,fork]
    simp only [mem_insert] at l
    grind only
  by_cases e : z = y
  · subst z
    have n : y ∉ fork D x a := by
      rw [fork,mem_insert]
      exact fun q => q.elim h.xy.symm (disjoint_left.mp h.left_set.symm h.top_new)
    have d := unused (show y ∉ ground R from fun m => h.fresh (h.old_sub m))
    rw [join,uses_insert h.renamed,d,ite_eq_right n]
    split <;> split <;> omega
  have v : z ∉ ground (join R U y) := fun i =>
    (mem_insert.mp (h.base_sub i)).elim e g
  rw [unused v]
  split <;> split <;> omega

theorem Step.still_simple (h : Step R U x D y a b) (i : t ∈ mid R U D y b) (j : x ∈ t) :
    Disjoint t (insert a D) := by
  rcases mem_insert.mp i with rfl | m
  · have v := (mem_insert.mp j).resolve_left h.xy
    exact False.elim (disjoint_left.mp h.right_set v h.root_new)
  exact Disjoint.mono_left (in_ground m) h.left_set.symm

end Sharp

end Representatives.Positions
