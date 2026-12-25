module

public import PositionDistinct

/-! A finite degree-two graph is a union of paths and isolated vertices exactly in the absence of a two-regular subgraph. We use the induced-subset formulation of this condition. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
variable {X Y Z : Finset α} {x y z : α} {f g : α → α}
  {G : α → α → Prop} [DecidableRel G]

def neighbours (G : α → α → Prop) [DecidableRel G] (X : Finset α) (x : α) := X.filter (G x)

def DegreeTwo (G : α → α → Prop) [DecidableRel G] (X : Finset α) :=
  ∀ x ∈ X, #(neighbours G X x) ≤ 2

def HasLeaf (G : α → α → Prop) [DecidableRel G] (X : Finset α) :=
  ∃ x ∈ X, #(neighbours G X x) ≤ 1

def Paths (G : α → α → Prop) [DecidableRel G] (X : Finset α) :=
  DegreeTwo G X ∧ ∀ Y ⊆ X, Y.Nonempty → HasLeaf G Y

structure Oriented (G : α → α → Prop) (Y : Finset α) (f : α → α) : Prop where
  edge : ∀ x ∈ Y, G x (f x)
  inject : Set.InjOn f ↑Y
  forward : ∀ x ∈ Y, f x ∈ Y → f (f x) ≠ x

structure Orbit (G : α → α → Prop) (Y : Finset α) (f g : α → α) : Prop where
  some : Y.Nonempty
  edges : Oriented G Y f
  succ : ∀ x ∈ Y, f x ∈ Y
  pred : ∀ x ∈ Y, g x ∈ Y
  left : ∀ x ∈ Y, g (f x) = x
  right : ∀ x ∈ Y, f (g x) = x

structure Trail (G : α → α → Prop) (X Y : Finset α) (f : α → α) (y : α) : Prop where
  edges : Oriented G Y f
  within : Y ⊆ X
  terminal : y ∈ X
  fresh : y ∉ Y
  last : ∃ x ∈ Y, f x = y
  range : ∀ x ∈ Y, f x ∈ insert y Y

omit [DecidableEq α] in
theorem mem_neighbours : y ∈ neighbours G X x ↔ y ∈ X ∧ G x y := mem_filter

omit [DecidableEq α] in
theorem DegreeTwo.restrict (d : DegreeTwo G X) (s : Y ⊆ X) : DegreeTwo G Y := by
  intro x m
  exact (card_le_card (filter_subset_filter _ s)).trans (d x (s m))

omit [DecidableEq α] [DecidableRel G] in
theorem Oriented.orbit (h : Oriented G Y f) (s : ∀ x ∈ Y, f x ∈ Y) (l : Y.Nonempty) :
    ∃ g, Orbit G Y f g := by
  classical
  have b : Y.image f = Y :=
    eq_of_subset_of_card_le (image_subset_iff.mpr s) (card_image_of_injOn h.inject).ge
  have d : ∀ x, ∃ y, x ∈ Y → y ∈ Y ∧ f y = x := by
    intro x
    by_cases q : x ∈ Y
    · obtain ⟨y,m,e⟩ := mem_image.mp (show x ∈ Y.image f by rw [b];exact q)
      exact ⟨y,fun _ => ⟨m,e⟩⟩
    exact ⟨x,fun a => False.elim (q a)⟩
  choose g v using d
  refine ⟨g,l,h,s,fun x m => (v x m).1,?_,fun x m => (v x m).2⟩
  intro x m
  exact h.inject (v _ (s _ m)).1 m (v _ (s _ m)).2

theorem Trail.free (p : Trail G X Y f y) (d : DegreeTwo G X)
    (s : ∀ a b, G a b → G b a) (a : x ∈ Y) (e : f x = y) (k : z ∈ X)
    (r : G y z) (q : z ≠ y) (n : z ≠ x) : ∀ u ∈ Y, f u ≠ z := by
  rintro u m rfl
  have l := (mem_insert.mp (p.range u m)).resolve_left q
  have b : f (f u) ∈ X := (insert_subset p.terminal p.within) (p.range _ l)
  have w := mem_neighbours.mpr ⟨p.within m,s _ _ (p.edges.edge u m)⟩
  have t := mem_neighbours.mpr ⟨b,p.edges.edge _ l⟩
  rcases third (d _ k) t w (p.edges.forward _ m l)
      (mem_neighbours.mpr ⟨p.terminal,s _ _ r⟩) with q | q
  · exact n (p.edges.inject l a (q.symm.trans e.symm))
  exact p.fresh (q.symm ▸ m)

end Representatives.Positions
