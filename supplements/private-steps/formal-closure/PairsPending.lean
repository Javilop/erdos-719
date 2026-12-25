module

public import Distances
import all PrivateDirections

/-! An ordered B pair of a pending target. The two holes and the two outside pins are distinct. -/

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

structure Duo (Y : Scene k F M) (t : Row α) (P : Row α → Row α) where
  left : Row α
  right : Row α
  pending : Pending Y t P
  clash : Clash k M t P left right

namespace Duo
variable (D' : Duo Y t P)

def edge (E : Duo Y t P) : Finset (Row α) := {E.left,E.right}
def aL (E : Duo Y t P) := gone t E.left
def aR (E : Duo Y t P) := gone t E.right
def bL (E : Duo Y t P) := gone E.left t
def bR (E : Duo Y t P) := gone E.right t
def tip (E : Duo Y t P) := Y.tip E.left
def holes (E : Duo Y t P) : Row α := {E.aL,E.aR}
def pins (E : Duo Y t P) : Row α := {E.bL,E.bR}
def other (E : Duo Y t P) : Duo Y t P := ⟨E.right,E.left,E.pending,E.clash.swap⟩

theorem edge_swap : D'.other.edge = D'.edge := pair_comm _ _
theorem hole_swap : D'.other.holes = D'.holes := pair_comm _ _
theorem pin_swap : D'.other.pins = D'.pins := pair_comm _ _

theorem adj : TypeB Y D'.left D'.right := (D'.pending.named D'.clash).1
theorem tip_swap : D'.other.tip = D'.tip := D'.adj.2

theorem pair : Duel k F M t D'.left (Y.P D'.left) D'.right (Y.P D'.right) false :=
  D'.pending.pair D'.clash

theorem oi : Own k M t D'.left := D'.clash.1
theorem oj : Own k M t D'.right := D'.clash.2.1
theorem diff : D'.left ≠ D'.right := D'.clash.2.2.1
theorem count : #D'.edge = 2 := pair_size D'.diff

include D' in
theorem size : #t = k := Y.frame.target_size D'.pending.target

theorem one : Move t D'.left D'.aL D'.bL := Y.frame.moveTarget D'.pending.target D'.oi
theorem two : Move t D'.right D'.aR D'.bR := D'.other.one

theorem a_ne : D'.aL ≠ D'.aR :=
  fun g => D'.diff (Y.frame.holes D'.pending.target D'.oi D'.oj g)

theorem b_ne : D'.bL ≠ D'.bR :=
  fun g => D'.diff (Y.frame.pins D'.pending.target D'.oi D'.oj g)

theorem dropL : Y.drop D'.left = D'.aR := D'.pair.swap.1
theorem dropR : Y.drop D'.right = D'.aL := D'.other.dropL
theorem lostL : Y.lost D'.left D'.right = D'.bL :=
  (D'.pending.named D'.clash).2.gone_eq.symm
theorem lostR : Y.lost D'.right D'.left = D'.bR := D'.other.lostL

theorem privL : Move D'.left (Y.P D'.left) D'.aR D'.tip := by
  have g := Y.move D'.adj.1.left
  rw [D'.dropL] at g
  exact g

theorem privR : Move D'.right (Y.P D'.right) D'.aL D'.tip := by
  have g := D'.other.privL
  rw [D'.tip_swap] at g
  exact g

theorem tip_out : D'.tip ∉ t := (Y.frame.pivot D'.pending.target D'.oi D'.pair.first).beyond
theorem tip_pins : D'.tip ∉ D'.pins := by
  intro g
  rcases mem_insert.mp g with e | e
  · exact D'.privL.fresh.2 (e.symm ▸ D'.one.fresh.1)
  exact D'.privR.fresh.2 ((mem_singleton.mp e).symm ▸ D'.two.fresh.1)

theorem hole_size : #D'.holes = 2 := pair_size D'.a_ne
theorem pin_size : #D'.pins = 2 := pair_size D'.b_ne

theorem shapeR : Shape t (Y.P D'.right) D'.holes {D'.tip,D'.bR} :=
  D'.two.shape.extend D'.privR D'.one.lost.1 D'.tip_out

theorem edge_mem : D'.edge ⊆ owners k M t := by
  intro j hj
  rcases mem_insert.mp hj with rfl | e
  · exact mem_owners.mpr D'.oi
  rw [mem_singleton.mp e]
  exact mem_owners.mpr D'.oj

theorem exclusive (E : Duo Y t P) (n : D'.edge ≠ E.edge) : D'.left ≠ E.left := by
  intro a
  have g := E.clash
  rw [←a] at g
  exact n (by rw [edge,edge,a,D'.pending.unique D'.clash g])

theorem disjoint (E : Duo Y t P) (n : D'.edge ≠ E.edge) : Disjoint D'.edge E.edge := by
  apply disjoint_left.mpr
  intro i hi hj
  rcases mem_insert.mp hi with rfl | g
  · rcases mem_insert.mp hj with e | e
    · exact D'.exclusive E n e
    exact D'.exclusive E.other (by rwa [E.edge_swap]) (mem_singleton.mp e)
  rw [mem_singleton.mp g] at hj
  rcases mem_insert.mp hj with e | e
  · exact D'.other.exclusive E (by rwa [D'.edge_swap]) e
  exact D'.other.exclusive E.other (by rwa [D'.edge_swap,E.edge_swap]) (mem_singleton.mp e)

theorem no_hole (m : Own k M t u) : gone t u ∈ D'.holes ↔ u ∈ D'.edge := by
  simp only [holes,edge,mem_insert,mem_singleton]
  exact ⟨fun g => g.imp (Y.frame.holes D'.pending.target m D'.oi)
    (Y.frame.holes D'.pending.target m D'.oj),fun g =>
      g.imp (congrArg (gone t)) (congrArg (gone t))⟩

theorem no_pin (m : Own k M t u) : gone u t ∈ D'.pins ↔ u ∈ D'.edge := by
  simp only [pins,edge,mem_insert,mem_singleton]
  exact ⟨fun g => g.imp (Y.frame.pins D'.pending.target m D'.oi)
    (Y.frame.pins D'.pending.target m D'.oj),fun g =>
      g.imp (congrArg (fun z => gone z t)) (congrArg (fun z => gone z t))⟩

theorem hole_disjoint (E : Duo Y t P) (n : D'.edge ≠ E.edge) : Disjoint D'.holes E.holes := by
  apply disjoint_left.mpr
  intro i hi hj
  have f := disjoint_left.mp (D'.disjoint E n)
  rcases mem_insert.mp hi with rfl | e
  · exact f (mem_insert_self _ _) ((E.no_hole D'.oi).mp hj)
  rw [mem_singleton.mp e] at hj
  exact f (mem_insert_of_mem (mem_singleton_self _)) ((E.no_hole D'.oj).mp hj)

theorem pin_disjoint (E : Duo Y t P) (n : D'.edge ≠ E.edge) : Disjoint D'.pins E.pins := by
  apply disjoint_left.mpr
  intro i hi hj
  have f := disjoint_left.mp (D'.disjoint E n)
  rcases mem_insert.mp hi with rfl | e
  · exact f (mem_insert_self _ _) ((E.no_pin D'.oi).mp hj)
  rw [mem_singleton.mp e] at hj
  exact f (mem_insert_of_mem (mem_singleton_self _)) ((E.no_pin D'.oj).mp hj)

end Duo

end PrivateCover.Full
