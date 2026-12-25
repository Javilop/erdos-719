module

public import PositionMatch

/-! Minimal obstructions are connected. If each resource has at most two users, distinct obstructions are disjoint. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
variable {γ : Type*} [DecidableEq γ] {N : α → Finset γ}
  {X Y Z R B D : Finset α} {x y z : α} {v : γ}

def ConnectedBy (r : α → α → Prop) (Y : Finset α) :=
  ∀ Z ⊂ Y, Z.Nonempty → ∃ x ∈ Z, ∃ y ∈ Y \ Z, r x y

def Share (N : α → Finset γ) (x y : α) := ∃ v ∈ N x, v ∈ N y

def Limited (N : α → Finset γ) (X : Finset α) :=
  ∀ v, #(X.filter fun x => v ∈ N x) ≤ 2

theorem third (s : #X ≤ 2) (m : x ∈ X) (l : y ∈ X) (n : x ≠ y) (a : z ∈ X) :
    z = x ∨ z = y := by
  by_contra! h
  have b : {z,x,y} ⊆ X := insert_subset a (insert_subset m (singleton_subset_iff.mpr l))
  have c := (card_le_card b).trans s
  rw [card_triple_eq_three_iff.mpr ⟨h.1,h.2,n⟩] at c
  omega

theorem Critical.connected (h : Critical N X) : ConnectedBy (Share N) X := by
  intro Z m a
  obtain ⟨x,b⟩ := a
  have c := h.2 Z m
  have d : X \ Z ⊂ X := (ssubset_iff_of_subset sdiff_subset).mpr
    ⟨x,m.1 b,fun l => (mem_sdiff.mp l).2 b⟩
  have e := h.2 _ d
  by_contra ng
  have q : Disjoint ((X \ Z).biUnion N) (Z.biUnion N) := by
    refine disjoint_left.mpr ?_
    intro v r s
    obtain ⟨i,u,k⟩ := mem_biUnion.mp s
    obtain ⟨j,l,w⟩ := mem_biUnion.mp r
    exact ng ⟨i,u,j,l,v,k,w⟩
  have g : #((X \ Z).biUnion N ∪ Z.biUnion N) < #X := by
    rw [←union_biUnion,sdiff_union_of_subset m.1]
    exact h.1
  rw [card_union_of_disjoint q] at g
  have f := card_sdiff_add_card_eq_card m.1
  omega

theorem Critical.closed (p : Limited N X) (h : Critical N Y) (i : Y ⊆ X)
    (a : x ∈ Y) (b : y ∈ X) (e : Share N x y) : y ∈ Y := by
  obtain ⟨v,u,w⟩ := e
  obtain ⟨z,c,d,f⟩ := h.twice a u
  rcases third (p v) (mem_filter.mpr ⟨i c,f⟩) (mem_filter.mpr ⟨i a,u⟩) d
      (mem_filter.mpr ⟨b,w⟩) with rfl | rfl
  · exact c
  exact a

theorem Critical.apart (p : Limited N X) (h : Critical N Y) (g : Critical N Z)
    (i : Y ⊆ X) (j : Z ⊆ X) (n : Y ≠ Z) : Disjoint Y Z := by
  by_contra ng
  have a := not_disjoint_iff_nonempty_inter.mp ng
  have b : Y ∩ Z ⊂ Y := by
    refine ssubset_def.mpr ⟨inter_subset_left,?_⟩
    intro k
    exact Nat.not_lt_of_ge (g.2 _ (Finset.ssubset_iff_subset_ne.mpr
      ⟨k.trans inter_subset_right,n⟩)) h.1
  obtain ⟨x,c,y,d,e⟩ := h.connected _ b a
  obtain ⟨u,v⟩ := mem_sdiff.mp d
  exact v (mem_inter.mpr ⟨u,g.closed p j (mem_inter.mp c).2 (i u) e⟩)

end Representatives.Positions
