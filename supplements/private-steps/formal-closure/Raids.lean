module

public import Replacement
import all PrivateDirections

/-! Selecting one compatible exchange per pair would increase the original packing. -/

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

variable {P C : Row α → Row α}

structure Raid (Y : Scene k F M) (t : Row α) (P : Row α → Row α) where
  aux : Aux Y t P
  row : Row α
  good : aux.Open
  pick : aux.Pick row
  safe : aux.Safe row

namespace Raid

def edge (z : Raid Y t P) := z.aux.pair.edge
def rows (z : Raid Y t P) := z.aux.trio z.row
def units (z : Raid Y t P) := z.aux.block

theorem impossible (g : Pending Y t P) (R : Finset (Row α) → Raid Y t P)
    (f : ∀ i ∈ edges Y t P, (R i).edge = i)
    (l : ∀ i ∈ edges Y t P, ∀ j ∈ edges Y t P, i ≠ j → Apart k (R i).rows (R j).rows) :
    False := by
  have b := Exchange.bundled (units := fun i => (R i).units) (rows := fun i => (R i).rows)
    Y.frame (V := edges Y t P) (fun _ _ => (R _).aux.exchange (R _).pick) l
  have c := g.lone_exchange
  have a : Apart k ((lonely Y t P).image P) ((edges Y t P).biUnion fun i => (R i).rows) := by
    intro x hx y hy
    obtain ⟨i,_,m⟩ := mem_biUnion.mp hy
    exact (R i).aux.lone_apart (R i).good (R i).safe _ hx _ m
  apply (c.add b Y.frame a).forbidden Y.frame g.target
  intro u hu
  by_cases e : u ∈ paired Y t P
  · obtain ⟨i,hi,m⟩ := mem_biUnion.mp e
    have q : u ∈ (R i).edge := by rw [f i hi];exact m
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_insert_of_mem q⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨hu,e⟩)

end Raid

def Sole (D' : Duo Y t P) := ∀ i ∈ edges Y t P, i = D'.edge

theorem Pending.singleton (_g : Pending Y t P) (s : #(edges Y t P) = 1)
    (D' : Duo Y t P) : Sole D' :=
  fun i b => card_le_one.mp s.le i b _ D'.member

theorem Aux.blocked (g : Aux Y t P) (s : Sole g.pair) : ∃ u, g.Witness u := by
  by_contra ng
  obtain ⟨r,x,y⟩ := g.choose
  let R : Raid Y t P := ⟨g,r,ng,x,y⟩
  apply Raid.impossible g.pair.pending (fun _ => R) (fun i a => (s i a).symm)
  exact fun _ a _ b n => False.elim (n ((s _ a).trans (s _ b).symm))

theorem Duo.sole_three (g : Duo Y t P) (e : k = 3) : Sole g := by
  have b := g.pending.count
  exact g.pending.singleton (by omega) g

theorem Duo.only_three (g : Duo Y t P) (e : k = 3) (y : TypeB Y g.left w) :
    Y.lost g.left w = g.bL := by
  by_contra ng
  let a : Aux Y t P := ⟨g,w,y,ng⟩
  obtain ⟨u,h⟩ := a.blocked (g.sole_three e)
  have f := (Y.frame.moveTarget g.pending.target (lonely_own h.1)).lost.1
  have n : gone t u ∉ insert a.dir a.pair.holes := fun b =>
    (mem_insert.mp b).elim h.2.2.2.2 (a.pair.other_hole h.1)
  have j : insert a.dir a.pair.holes ⊆ t :=
    insert_subset a.dir_ok.1 (insert_subset a.pair.one.lost.1
      (singleton_subset_iff.mpr a.pair.two.lost.1))
  have p := eq_of_subset_of_card_le j (by rw [a.count,g.size,e])
  exact n (p.symm ▸ f)

end PrivateCover.Full
