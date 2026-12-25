module

public import Mixed
import all PrivateDirections

/-! A special request written at its designated single, retaining the actual representatives. -/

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

open _root_.PrivateCover.Full.Finite

structure Ticket (Y : Scene k F M) (t v : Row α) where
  center : Row α
  first : Row α
  aux : Row α
  last : Row α
  book : Bool
  info : SpecialAt k F M t center first v (Y.P v) aux last (Y.P last)
  form : if book then gone t last = Y.drop v else Y.tip last = gone v t

theorem Special.ticket (x : Special k F M t v) (Y : Scene k F M) :
    Nonempty (Ticket Y t v) := by
  obtain ⟨u,p,q,r,w,s,b⟩ := x
  obtain rfl := b.J.unique b.A.second.1 (Y.good _ (mem_singles.mpr ⟨b.A.right.1,b.J⟩)).1
  obtain rfl := b.K.unique b.B.second.1 (Y.good _ (mem_singles.mpr ⟨b.B.right.1,b.K⟩)).1
  rcases Y.frame.matching b.A.left.1 b.A.first.1 b.B.first.1 with h | h
  · have g : gone t w = Y.drop v := b.B.swap.1.symm.trans (h.symm.trans b.A.swap.2.2)
    exact ⟨u,p,r,w,true,b,g⟩
  have g : Y.tip w = gone v t := b.B.swap.2.2.symm.trans (h.symm.trans b.A.swap.1)
  exact ⟨u,p,r,w,false,b,g⟩

namespace Ticket
variable (r' : Ticket Y t v)

def middle (r' : Ticket Y t v) := gone t r'.center
def cut (r' : Ticket Y t v) := gone t r'.last
def added (r' : Ticket Y t v) := Y.tip r'.last
def pin (r' : Ticket Y t v) := gone r'.last t

include r' in
theorem single : v ∈ singles k F M := mem_singles.mpr ⟨r'.info.A.right.1,r'.info.J⟩

theorem other_single : r'.last ∈ singles k F M :=
  mem_singles.mpr ⟨r'.info.B.right.1,r'.info.K⟩

theorem rich_mem : r'.center ∈ Full.rich k F M :=
  mem_rich.mpr ⟨r'.info.A.left.1,fun j => r'.info.distinct
    (j.unique r'.info.A.first.1 r'.info.B.first.1)⟩

include r' in
theorem target : Target F M t := r'.info.A.target

theorem owners_ne : v ≠ r'.last :=
  r'.info.A.different r'.info.B r'.info.distinct r'.info.J

theorem trial : Trial k F M r'.center v r'.last :=
  Y.frame.trial r'.info.A.left.1 r'.info.A.right.1 r'.info.B.right.1
    r'.info.A.ne r'.info.B.ne r'.owners_ne r'.info.A.link r'.info.B.link (.inr (.inl r'.info.J))

include r' in
theorem main : Move v t (gone v t) (gone t v) :=
  (Y.frame.moveTarget r'.target r'.info.A.right).reverse

theorem centre_move : Move t r'.center r'.middle (Y.tip v) := by
  have g := Y.frame.moveTarget r'.target r'.info.A.left
  have b : Y.tip v = gone r'.center t := r'.info.A.swap.2.1
  rw [b]
  exact g

theorem first_move : Move r'.center r'.first (Y.drop v) (gone v t) := by
  have g := Y.frame.movePrivate r'.info.A.left.1 r'.info.A.first.1
  have i : gone r'.center r'.first = Y.drop v := r'.info.A.swap.2.2
  have j : gone r'.first r'.center = gone v t := r'.info.A.swap.1
  rwa [i,j] at g

theorem aux_move : Move r'.center r'.aux r'.cut r'.added := by
  have g := Y.frame.movePrivate r'.info.B.left.1 r'.info.B.first.1
  have i : gone r'.center r'.aux = r'.cut := r'.info.B.swap.1
  have j : gone r'.aux r'.center = r'.added := r'.info.B.swap.2.2
  rwa [i,j] at g

theorem last_move : Move t r'.last r'.cut r'.pin :=
  Y.frame.moveTarget r'.target r'.info.B.right

theorem last_private : Move r'.last (Y.P r'.last) r'.middle r'.added := by
  have g := Y.move r'.other_single
  have i : Y.drop r'.last = r'.middle := r'.info.B.swap.2.1
  rw [i] at g
  exact g

theorem complete : ∀ a, Private k F M r'.center a → a = r'.first ∨ a = r'.aux := r'.info.full

theorem extraE :
    Scope k F M {r'.center,v} (replaceRow t (gone t v) (Y.tip v)) := by
  obtain ⟨z,hz,g,j,l⟩ := Y.frame.gain r'.trial r'.info.A.left.1 r'.info.A.right.1
    r'.info.B.right.1 r'.info.A.ne r'.info.B.ne r'.owners_ne r'.info.A.first.1
    (Y.good _ r'.single) r'.info.A.touch
  have n : z ≠ t := fun e => disjoint_tests
    (e.symm ▸ rev r'.info.B.right.2)
    (hz.avoid r'.info.B.right.1 (by simp [r'.info.B.ne.symm,r'.owners_ne.symm]))
  have m : Move t z (gone t v) (gone r'.center t) := r'.info.A.exit_side hz.1 g j l n
  have b : Y.tip v = gone r'.center t := r'.info.A.swap.2.1
  rw [←b] at m
  unfold replaceRow
  exact m.build ▸ hz

theorem extraL : Scope k F M {r'.center,r'.last} (replaceRow t r'.middle r'.pin) := by
  obtain ⟨z,hz,g,j,l⟩ := Y.frame.gain r'.trial.swap r'.info.B.left.1 r'.info.B.right.1
    r'.info.A.right.1 r'.info.B.ne r'.info.A.ne r'.owners_ne.symm r'.info.B.first.1
    (Y.good _ r'.other_single) r'.info.B.touch
  have n : z ≠ t := fun e => disjoint_tests
    (e.symm ▸ rev r'.info.A.right.2)
    (hz.avoid r'.info.A.right.1 (by simp [r'.info.A.ne.symm,r'.owners_ne]))
  have m : Move t z r'.middle r'.pin := r'.info.B.exit_side hz.1 g j l n
  unfold replaceRow
  exact m.build ▸ hz

end Ticket

end PrivateCover.Full
