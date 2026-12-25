module

public import ComponentMove

/-! An incompatible local row and an incident double row can simultaneously occupy the two corresponding positions. -/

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

structure Switch (F : Family α) (S P : Parts α) (i j : Part α) (t u : Row α) : Prop where
  prod : Product F S P
  shield : Shield F S P
  first : i ∈ S
  second : j ∈ S
  diff : i ≠ j
  double : t ∈ both F S P
  edges : contacts S t = {i,j}
  row : t = i.1 ∪ j.1
  single : u ∈ lone F S P i
  clash : ¬Compatible P t u

def others (S : Parts α) (i j : Part α) := S \ {i,j}

def changed (S : Parts α) (i j : Part α) (t u : Row α) :=
  insert (revise i u) (insert (revise j t) (others S i j))

theorem mem_others : k ∈ others S i j ↔ k ∈ S ∧ k ≠ i ∧ k ≠ j := by
  simp only [others,mem_sdiff,mem_insert,mem_singleton,not_or]

theorem Switch.sub (d : Switch F S P i j t u) : i.1 ⊆ u :=
  (mem_lone.mp d.single).1.rep d.prod (sole_member d.single)

theorem Switch.edge (d : Switch F S P i j t u) : j ∈ contacts S t := by
  rw [d.edges]
  simp

theorem Switch.right (d : Switch F S P i j t u) : j.1 ⊆ t :=
  (mem_both.mp d.double).1.rep d.prod d.edge

theorem Switch.no_other (d : Switch F S P i j t u) : Disjoint u j.1 := by
  refine disjoint_left.mpr ?_
  intro x a b
  have n := disjoint_left.mp (d.prod.reps _ d.first _ d.second d.diff).symm b
  have q : i.1 ⊆ t := by rw [d.row];exact subset_union_left
  exact d.clash (.inl (touch_sub (insert_face (d.prod.single _ d.first).left n)
    (insert_subset (by rw [d.row];exact mem_union_right _ b) q) (insert_subset a d.sub)))

theorem Switch.product (d : Switch F S P i j t u) :
    Product F (changed S i j t u) P := by
  have o := d.prod
  have a := (mem_both.mp d.double).1
  have b := (mem_lone.mp d.single).1
  have c := restrict_singles o (show others S i j ⊆ S from sdiff_subset)
  have f : Product F (insert (revise j t) (others S i j)) P := by
    refine insert_single c (revise_single o d.second a.1 d.right)
      (by rw [revise_owner d.right];exact d.shield.clean o a d.edge) ?_ ?_
    · intro k m
      obtain ⟨l,r,s⟩ := mem_others.mp m
      rw [revise_owner d.right]
      apply not_touch.mp
      intro q
      have z := mem_contacts.mpr ⟨l,q⟩
      rw [d.edges,mem_insert,mem_singleton] at z
      exact z.elim r s
    intro k m
    obtain ⟨l,_,s⟩ := mem_others.mp m
    exact o.reps _ d.second _ l s.symm
  refine insert_single f (revise_single o d.first b.1 d.sub)
    (by rw [revise_owner d.sub];exact d.shield.clean o b (sole_member d.single)) ?_ ?_
  · intro k m
    rw [revise_owner d.sub]
    rcases mem_insert.mp m with rfl | l
    · rw [revise_owner d.right]
      exact (not_touch.mp (fun h => d.clash (.inl h))).flip
    obtain ⟨e,r,_⟩ := mem_others.mp l
    exact (lone_local d.single).avoids _ e r
  intro k m
  rcases mem_insert.mp m with rfl | l
  · exact o.reps i d.first j d.second d.diff
  obtain ⟨e,r,_⟩ := mem_others.mp l
  exact o.reps _ d.first _ e r.symm

end Representatives.Positions
