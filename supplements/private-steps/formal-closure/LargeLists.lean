module

public import RichData
import all PrivateDirections

/-! One ordinary purchase suffices for every private list of length at least three, and for every top in rank at least four. -/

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

theorem Frame.near_slot (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (x : Private k F M u p) :
    Touch k p t ↔ gone u p = gone u t ∨ gone p u = gone t u :=
  (h.movePrivate oi.1 x).close_iff (h.private_size x) (h.moveTarget ht oi).reverse

theorem Frame.stranded (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (x : Private k F M u p) (y : Private k F M u q) (z : Private k F M u r)
    (a : Avoid k p t) (b : Touch k q t) (c : Touch k r t) : q = r := by
  have i := h.matching oi.1 x y
  have j := h.matching oi.1 x z
  have l := h.matching oi.1 y z
  have f := (h.near_slot ht oi y).mp b
  have g := (h.near_slot ht oi z).mp c
  have n := mt (h.near_slot ht oi x).mpr (not_touch.mpr a)
  have e : gone u q = gone u r := by grind only
  have v : gone q u = gone r u := by grind only
  exact h.slot_eq oi.1 y z false e v

theorem Frame.long_paid (h : Frame k F M) (a : u ∈ M)
    (x : Private k F M u p) (y : Private k F M u q) (z : Private k F M u r)
    (i : p ≠ q) (j : p ≠ r) (l : q ≠ r) : Normal k F M u := by
  obtain ⟨A,b⟩ := h.pay a x (s := ∅) (by simp)
  refine ⟨A,b.good,b.bound,b.rep,?_,?_,?_⟩
  · intro t ht oi miss
    have d := (b.miss _ oi.2 miss).1
    right
    by_cases q' : Touch k q t
    · exact ⟨_,_,⟨x,d⟩,⟨z,not_touch.mp fun g => l (h.stranded ht oi x y z d q' g)⟩,j⟩
    exact ⟨_,_,⟨x,d⟩,⟨y,not_touch.mp q'⟩,i⟩
  · intro _ _ _ _ _ _ f
    have e := f _ x
    have g := f _ y
    have m := f _ z
    grind only
  rintro ⟨_,_,f⟩
  have e := f.2.2.2.2 _ x
  have g := f.2.2.2.2 _ y
  have m := f.2.2.2.2 _ z
  grind only

theorem Frame.top_paid (h : Frame k F M) (a : u ∈ M) (b : 4 ≤ k)
    (x : Private k F M u p) (y : Private k F M u q) (n : gone u p ≠ gone u q) :
    Normal k F M u := by
  have m : p ≠ q := fun c => n (c ▸ rfl)
  have e := (h.matching a x y).resolve_left n
  obtain ⟨A,f⟩ := h.pay a x (s := {gone u q}) (by simp; omega)
  refine ⟨A,f.good,f.bound,f.rep,?_,fun e => False.elim (by omega),fun z => False.elim (n (z.same x y))⟩
  intro t ht oi miss
  obtain ⟨d,g⟩ := f.miss _ oi.2 miss
  refine .inr ⟨_,_,⟨x,d⟩,⟨y,not_touch.mp fun b => ?_⟩,m⟩
  rcases (h.near_slot ht oi y).mp b with j | j
  · exact g (by rw [(h.moveTarget ht oi).2,j])
  exact disjoint_tests ((h.near_slot ht oi x).mpr (.inr (e.trans j))) d

theorem Frame.hard_two (h : Frame k F M) (f : u ∈ hard k F M) :
    ∃ p q, Private k F M u p ∧ Private k F M u q ∧ p ≠ q ∧
      ∀ z, Private k F M u z → z = p ∨ z = q := by
  obtain ⟨a,b⟩ := mem_hard.mp f
  obtain ⟨p,q,x,y,n⟩ := h.two_private a
  refine ⟨p,q,x,y,n,fun z hz => ?_⟩
  by_cases e : z = p
  · exact .inl e
  exact .inr (by_contra fun g => b (h.long_paid (mem_rich.mp a).1 x y hz n (Ne.symm e)
    (Ne.symm g)))

end PrivateCover.Full
