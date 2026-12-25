module

public import UniqueSheet
import all PrivateDirections

/-! Each numerical contact score is exactly the score of the associated finite roster. The initial roster agrees with the original packing and its private choices. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

open _root_.PrivateCover.Full.Finite

variable {X : Chart α} {T : Board} {L W V : List ℕ} {a₁ a₂ m₁ m₂ b₁ j₁ j₂ : ℕ}

variable {Y : Scene 4 F M} {D' : Sheet} {G H' : Pose} {j' : Slot} {i' : Entry α}


def total (G : Pose) := ((G ×ˢ G).filter fun z => near z.1.2 z.2.2).length

def readPair (X : Chart α) (e : Slot × Slot) := (readSlot X e.1,readSlot X e.2)

theorem read_inj (t : Trusted Y X D') (p : onSheet D' G = true) {a b : Slot}
    (i : a ∈ G) (j : b ∈ G) (e : readSlot X a = readSlot X b) : a = b := by
  obtain ⟨l,r⟩ := Prod.mk.inj e
  have x := on_slot p i
  have y := on_slot p j
  exact Prod.ext (((t.known x.fst).1.inj (t.known y.fst).1).mp l)
    (((t.known x.snd).1.inj (t.known y.snd).1).mp r)

theorem roster_score (t : Trusted Y X D') (p : onSheet D' G = true) (g : ordered G = true) :
    score (roster X G) = total G := by
  let A := (G ×ˢ G).filter fun z => near z.1.2 z.2.2
  have i : ∀ a ∈ A, ∀ b ∈ A, readPair X a = readPair X b → a = b := by
    rintro ⟨a,b⟩ x ⟨c,d⟩ y e
    obtain ⟨l,r⟩ := Prod.mk.inj e
    obtain ⟨m,n⟩ := List.mem_product.mp (List.mem_filter.mp x).1
    obtain ⟨s,w⟩ := List.mem_product.mp (List.mem_filter.mp y).1
    exact Prod.ext (read_inj t p m s l) (read_inj t p n w r)
  have f : G.Nodup := (slots_valid t p g).2.of_map _
  have b : A.Nodup := (f.product f).filter _
  have eq : meet (roster X G) = (A.map (readPair X)).toFinset := by
    ext z
    obtain ⟨e,d⟩ := z
    rw [mem_meet,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨x,y,h⟩
      obtain ⟨a,l,rfl⟩ := mem_roster.mp x
      obtain ⟨b,r,rfl⟩ := mem_roster.mp y
      have j := (on_slot p l).snd
      refine ⟨(a,b),List.mem_filter.mpr ⟨List.mem_product.mpr ⟨l,r⟩,?_⟩,rfl⟩
      exact ((t.known j).1.test (t.size j) _).mpr h
    rintro ⟨⟨a,b⟩,q,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨m,s⟩ := List.mem_filter.mp q
    obtain ⟨l,r⟩ := List.mem_product.mp m
    have j := (on_slot p l).snd
    exact ⟨in_roster l,in_roster r,((t.known j).1.test (t.size j) _).mp s⟩
  rw [score,eq,List.toFinset_card_of_nodup (b.map_on i),List.length_map]
  rfl

theorem roster_count (t : Trusted Y X D') (p : onSheet D' G = true) (g : ordered G = true) :
    #(roster X G) = G.length := by
  rw [roster,List.toFinset_card_of_nodup (slots_valid t p g).2,List.length_map]

def singleCards (D : Sheet) := D.board.cards.all fun c => c.priv.length == 1

theorem single_slot (t : Trusted Y X D') (a : singleCards D' = true) {c : Card}
    (e : c ∈ D'.board.cards) : X.val (c.priv.headD 0) = Y.P (X.val c.id) := by
  have l := beq_iff_eq.mp (List.all_eq_true.mp a _ e)
  have j := t.base.rows c e
  have y := Y.good _ (mem_singles.mpr ⟨j.mem,j.single l⟩)
  obtain ⟨u,i⟩ := List.length_eq_one_iff.mp l
  exact y.2 _ (j.options _ (by simp [i])).2

theorem initial_roster (t : Trusted Y X D') (a : singleCards D' = true) :
    roster X D'.start = initial Y (group X D') := by
  ext i
  rw [mem_roster,mem_initial]
  constructor
  · rintro ⟨e,m,rfl⟩
    obtain ⟨c,y,rfl⟩ := List.mem_map.mp m
    exact ⟨in_space (position_mem y),single_slot t a y⟩
  rintro ⟨g,y⟩
  obtain ⟨j,h,n⟩ := mem_space.mp g
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp h
  exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,Prod.ext n ((single_slot t a m).trans
    ((congrArg Y.P n).trans y.symm))⟩

end PrivateCover.Full.Unique
