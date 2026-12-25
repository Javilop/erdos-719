module

public import PositionHelpers

/-! The enlarged obligations still fit the original budget. All paid faces can be fixed before assigning any pending row. -/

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

theorem dense_all (o : Product F S P) (s : Stable F S P) :
    ∃ C, Budget C (2 * #P) ∧ ∀ g ∈ P, Dense F S P g C := by
  obtain ⟨Z,p⟩ := plan_exists o s
  obtain ⟨A,a,d⟩ := crowded_budget o
  obtain ⟨B,b,e⟩ := Budget.fixed (f := BroadBuy F S P Z) (V := regular F S P)
    (fun _ m => dense_purchase o s p m)
  have f := (b.union (p.local_budget o)).union a
  rw [←Nat.mul_add,←Nat.mul_add,partition_size] at f
  refine ⟨_,f,?_⟩
  have v : ∀ g ∈ regular F S P, ∃ C ⊆ B, Assists F S P Z g C := by
    intro g i
    obtain ⟨_,h,u,w⟩ := e g i
    exact ⟨_,h,u.1.mono subset_union_left,w⟩
  intro g h
  by_cases k : g ∈ crowded S P
  · have l : Label S g := (mem_crowded.mp k).2.1
    exact (Dense.labelled (d _ k) l).mono subset_union_right
  by_cases l : g ∈ hardSet F S P
  · have t : Label S g := (mem_hard.mp l).2.1.three o h
    exact (Dense.labelled (p.supply o v l) t).mono subset_union_left
  obtain ⟨_,u,r,_⟩ := e g (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,k⟩,l⟩)
  exact r.mono ((u.trans subset_union_left).trans subset_union_left)

structure Reserved (F : Family α) (S P : Parts α) (C : Family α) : Prop where
  basic : Settled F S P C
  dense : ∀ g ∈ P, Dense F S P g C

theorem reserve (o : Product F S P) (s : Stable F S P) :
    ∃ C, Budget C (2 * #S + 3 * #P) ∧ Reserved F S P C := by
  obtain ⟨A,b,h⟩ := dense_all o s
  have d : Budget (P.image Prod.fst) #P := Budget.image fun _ l => (o.pair _ l).core
  have w := ((pre_budget o).union b).union d
  refine ⟨_,w.grow (by omega),⟨subset_union_left.trans subset_union_left,?_,?_⟩,
    fun _ m => (h _ m).mono (subset_union_right.trans subset_union_left)⟩
  · rintro t ⟨g,l,r⟩
    by_cases q : g.1 ⊆ t
    · exact ⟨_,mem_union_right _ (mem_image_of_mem _ l),q⟩
    exact ((h _ l).1.1.block (o.pair _ l) r q).mono subset_union_left
  intro i l T m
  obtain ⟨g,j,k⟩ := s.witness o l m
  exact ((h _ j).1.2 _ l _ k).mono (subset_union_right.trans subset_union_left)

end Representatives.Positions
