module

public import PositionInterval

/-! Every minimal Hall obstruction is a bad interval. Its joining vertices are precisely the available contacts on those rows. -/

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

variable {assign : Row α → Part α}

def middle (F : Family α) (S P : Parts α) (B : Family α) :=
  (B.biUnion (slots F S P)).image Prod.fst

theorem member_shared {z : Slot α} (m : t ∈ both F S P) (n : t ≠ u)
    (a : z ∈ slots F S P t) (b : z ∈ slots F S P u) :
    z.1 ∈ contacts S t ∧ z.1 ∈ contacts S u ∧ ¬Compatible P t u := by
  obtain ⟨r,q⟩ := mem_slots.mp a
  obtain ⟨s,w⟩ := mem_slots.mp b
  have x := (mem_ends.mp r).1
  exact ⟨x,(mem_ends.mp s).1,(ticket_only m x (q.symm.trans w)).resolve_left n⟩

theorem Critical.join (h : Critical (slots F S P) B) (d : B ⊆ both F S P)
    (m : i ∈ middle F S P B) : Cross S P B i := by
  obtain ⟨z,l,rfl⟩ := mem_image.mp m
  obtain ⟨t,a,b⟩ := mem_biUnion.mp l
  obtain ⟨u,c,n,e⟩ := h.twice a b
  exact ⟨t,a,u,c,n.symm,member_shared (d a) n.symm b e⟩

theorem Critical.interval (o : Product F S P) (h : Critical (slots F S P) B)
    (d : B ⊆ both F S P) : Interval F S P B (middle F S P B) := by
  refine ⟨d,fun _ m => h.join d m,?_,?_⟩
  · intro Y m a
    obtain ⟨t,i,u,j,z,l,k⟩ := h.connected _ m a
    have e : z.1 ∈ middle F S P B := mem_image_of_mem _
      (mem_biUnion.mpr ⟨_,m.1 i,l⟩)
    have n : t ≠ u := fun p => (mem_sdiff.mp j).2 (p ▸ i)
    exact ⟨t,i,u,j,_,e,member_shared (d (m.1 i)) n l k⟩
  have f : #(middle F S P B) = #(B.biUnion (slots F S P)) := by
    refine card_image_iff.mpr ?_
    intro z m y l e
    exact (h.join d (mem_image_of_mem _ m)).unique o d m l rfl e.symm
  rw [f,h.size]

theorem Critical.bad (o : Product F S P) (h : Critical (slots F S P) B)
    (d : B ⊆ both F S P) : Bad F S P B := by
  refine ⟨_,h.interval o d,?_⟩
  intro t m i l n
  apply block_iff.mpr
  intro a
  have b : ticket F S P t i ∈ slots F S P t :=
    mem_image_of_mem _ (mem_ends.mpr ⟨l,a⟩)
  exact n (mem_image_of_mem Prod.fst (mem_biUnion.mpr ⟨_,m,b⟩))

theorem enough_criterion (o : Product F S P) :
    Enough (slots F S P) (both F S P \ R) ↔
      ∀ B, Bad F S P B → ∃ t ∈ B, t ∈ R := by
  constructor
  · exact fun h B m => (m.small o).2.met (m.small o).1 h
  intro h B m
  by_contra! ng
  obtain ⟨C,c,d⟩ := Small.critical (show Small (slots F S P) B from ng)
  obtain ⟨t,l,k⟩ := h _ (d.bad o ((c.trans m).trans sdiff_subset))
  exact (mem_sdiff.mp (m (c l))).2 k

end Representatives.Positions
