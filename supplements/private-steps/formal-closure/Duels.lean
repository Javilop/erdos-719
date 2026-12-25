module

public import Slots
import all PrivateDirections

/-! A private contact across a target, with its unique escaping corner. -/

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

structure Duel (k : ℕ) (F M : Finset (Row α)) (t u p v q : Row α) (o : Bool) : Prop where
  frame : Frame k F M
  target : Target F M t
  left : Own k M t u
  right : Own k M t v
  ne : u ≠ v
  first : Candidate k F M t u p
  second : Candidate k F M t v q
  swap : Swap t u p v q o

variable {o l₁ l₂ : Bool}

theorem Frame.duel (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (ne : u ≠ v) (a : Candidate k F M t u p)
    (b : Candidate k F M t v q) (e : Touch k p q) :
    ∃ o, Duel k F M t u p v q o := by
  rcases (h.crossing ht oi oj ne a b).mp e with x | y
  · exact ⟨true,h,ht,oi,oj,ne,a,b,x⟩
  exact ⟨false,h,ht,oi,oj,ne,a,b,y⟩

namespace Duel

theorem rev (x : Duel k F M t u p v q o) : Duel k F M t v q u p o :=
  ⟨x.frame,x.target,x.right,x.left,x.ne.symm,x.second,x.first,x.swap.symm⟩

theorem touch (x : Duel k F M t u p v q o) : Touch k p q := by
  apply (x.frame.crossing x.target x.left x.right x.ne x.first x.second).mpr
  cases o
  · exact .inr x.swap
  exact .inl x.swap

theorem link (x : Duel k F M t u p v q o) : Link k F M u v :=
  ⟨_,_,x.first.1,x.second.1,x.touch⟩

theorem block (x : Duel k F M t u p v q o) (s : Sits k F M v) : Block k F M t u p v q :=
  ⟨x.right,x.ne,s,x.second,x.touch⟩

theorem other (x : Duel k F M t u p v q o) :
    slot u p (!o) ≠ slot t v (!o) :=
  x.frame.slot_exclude x.target x.left x.right x.ne x.first o x.swap.1

theorem exit_side (x : Duel k F M t u p v q o) (hz : z ∈ F) (uz : Touch k u z)
    (vz : Touch k v z) (zp : Avoid k z p) (e : z ≠ t) : OnSide t u v z o := by
  have mid : ¬ OnSide t v u z o := fun b =>
    disjoint_tests ((x.frame.side_touch x.target x.left x.first hz b).mpr
      ⟨.inr x.swap.1.symm,.inl rfl⟩) zp
  rcases x.frame.grid x.target x.left x.right x.ne hz uz vz with a | b | c | d
  · exact False.elim (e a)
  · cases o
    · exact b
    exact False.elim (mid b)
  · cases o
    · exact False.elim (mid c)
    exact c
  apply False.elim
  apply disjoint_tests _ zp
  apply (d.close_iff (x.frame.size _ hz) (x.frame.movePrivate x.left.1 x.first.1)).mpr
  cases o
  · exact .inl x.swap.1.symm
  exact .inr x.swap.1.symm

theorem other_clear (x : Duel k F M t u p v q o)
    (other : Candidate k F M t u r) (ne : p ≠ r) : Avoid k r q :=
  not_touch.mp fun e =>
    ne (x.frame.per_opponent x.target x.left x.right x.ne x.first other x.second x.touch e)

theorem no_extra (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (ne : p ≠ r) (e : v ≠ w) : Avoid k q s := by
  have a := (x.frame.coded x.target x.left x.right x.ne x.first x.second).mp x.touch
  have b := (x.frame.coded x.target x.left y.right y.ne y.first y.second).mp y.touch
  apply not_touch.mp
  intro z
  have c := (x.frame.coded x.target x.right y.right e x.second y.second).mp z
  exact ne (x.frame.word_inj x.target x.left x.first y.first
    (a.word_eq.trans (c.word_eq.trans b.word_eq.symm)))

end Duel

end PrivateCover.Full
