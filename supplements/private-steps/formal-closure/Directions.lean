module

public import Designated
import all PrivateDirections

/-! Directions available at a single. All marked positions in rank at least four fit their local budget. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

variable [Nonempty α]

variable {Y : Scene k F M}

def Reading (Y : Scene k F M) (u : Row α) (a : α) : Prop :=
  (∃ v, TypeA Y u v ∧ a = Y.tip v) ∨
    (∃ v, TypeB Y u v ∧ a = Y.lost u v) ∨
    (∃ t, Special k F M t u ∧ a = gone u t)

def dirs (Y : Scene k F M) (u : Row α) :=
  (Y.base u).filter (Reading Y u)

def bdirs (Y : Scene k F M) (u : Row α) :=
  (Y.base u).filter fun a => ∃ v, TypeB Y u v ∧ a = Y.lost u v

def Large (Y : Scene k F M) (u : Row α) := k - 3 < #(dirs Y u)

def HighB (Y : Scene k F M) (u : Row α) := k - 3 < #(bdirs Y u)

theorem mem_dirs : a ∈ dirs Y u ↔ Reading Y u a := by
  refine ⟨fun g => (mem_filter.mp g).2,fun g => mem_filter.mpr ⟨?_,g⟩⟩
  rcases g with ⟨_,x,rfl⟩ | ⟨_,x,rfl⟩ | ⟨_,x,rfl⟩
  · exact x.in_base
  · exact x.1.in_base
  obtain ⟨p⟩ := x.ticket Y
  exact p.direction_base

theorem mem_bdirs : a ∈ bdirs Y u ↔ ∃ v, TypeB Y u v ∧ a = Y.lost u v := by
  refine ⟨fun g => (mem_filter.mp g).2,fun g => mem_filter.mpr ⟨?_,g⟩⟩
  obtain ⟨_,x,rfl⟩ := g
  exact x.1.in_base

theorem TypeA.direction (x : TypeA Y u v) : Y.tip v ∈ dirs Y u :=
  mem_dirs.mpr (.inl ⟨_,x,rfl⟩)

theorem TypeB.direction (x : TypeB Y u v) : Y.lost u v ∈ dirs Y u :=
  mem_dirs.mpr (.inr (.inl ⟨_,x,rfl⟩))

theorem TypeB.drop_inj (x : TypeB Y u v) (y : TypeB Y u w) (g : Y.drop v = Y.drop w) :
    v = w := by_contra fun ng => (x.forced y ng).1 g

theorem TypeA.tip_inj (x : TypeA Y u v) (y : TypeA Y u w) (g : Y.tip v = Y.tip w) :
    v = w := by_contra fun ng => (x.separate y ng).1 g

theorem Adj.names_inj (x : Adj Y u v) (y : Adj Y u w)
    (a : Y.lost u v = Y.lost u w) (b : Y.lost v u = Y.lost w u) : v = w := by
  have g := x.move
  rw [a,b] at g
  exact private_neighbour x.q y.v_mem (by rw [g.same y.move];exact y.q)

theorem TypeA.distinct (x : TypeA Y u v) (y : TypeA Y u w) : Y.tip v ≠ Y.lost u w := by
  by_cases e : v = w
  · subst w
    exact x.1.diff
  exact (x.separate y e).2.1

theorem Ticket.no_large (r' : Ticket Y t u) (b : 4 ≤ k) : ¬Large Y u := by
  have g := Y.base_size r'.single
  by_cases a : ∃ v, TypeA Y u v
  · obtain ⟨v,hv⟩ := a
    have e := (r'.at_A hv).1
    have d : r'.middle ≠ gone u t := fun z =>
      r'.main.lost.2 (z ▸ r'.centre_move.lost.1)
    have f : r'.cut ≠ gone u t := fun z =>
      r'.main.lost.2 (z ▸ r'.last_move.lost.1)
    let L := ((Y.base u).erase r'.middle).erase r'.cut
    have m : dirs Y u ⊆ L := by
      intro i hi
      have j := (mem_filter.mp hi).1
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,j⟩⟩ <;>
        rcases mem_dirs.mp hi with ⟨_,x,rfl⟩ | ⟨_,x,rfl⟩ | ⟨t',x,rfl⟩
      · exact (r'.at_A x).2.2.2
      · rw [r'.at_B x]; exact f.symm
      · rw [←r'.same_direction (Classical.choice (x.ticket Y))];exact f.symm
      · exact (r'.at_A x).2.2.1
      · rw [r'.at_B x]; exact d.symm
      · rw [←r'.same_direction (Classical.choice (x.ticket Y))];exact d.symm
    have j := card_erase_add_one r'.middle_base
    have l := card_erase_add_one (mem_erase.mpr ⟨r'.inner_diff.symm,r'.cut_base e⟩)
    have y := card_le_card m
    unfold L at y
    unfold Large
    omega
  have m : dirs Y u ⊆ {gone u t} := by
    intro i hi
    apply mem_singleton.mpr
    rcases mem_dirs.mp hi with ⟨_,x,rfl⟩ | ⟨_,x,rfl⟩ | ⟨_,x,rfl⟩
    · exact False.elim (a ⟨_,x⟩)
    · exact r'.at_B x
    exact (r'.same_direction (Classical.choice (x.ticket Y))).symm
  have y := card_le_card m
  rw [card_singleton] at y
  unfold Large
  omega

end PrivateCover.Full
