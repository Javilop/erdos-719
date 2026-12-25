module

public import Duels
import all PrivateDirections

/-! Two varying contacts with singles would create a packing gain in their induced pair. -/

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

variable {o l₁ : Bool}

theorem Frame.grid_clear (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (ne : u ≠ v) (hp : Candidate k F M t u p)
    (hz : z ∈ F) (uz : Touch k u z) (vz : Touch k v z)
    (no : ∀ s, slot u p s ≠ slot t v s) (_nz : z ≠ t) : Avoid k z p := by
  have uv := h.pk u oi.1 v oj.1 ne
  have e : u ≠ z := fun a => disjoint_tests (rev vz) (a ▸ uv)
  have f := move_touch (h.rep_size oi.1) (h.size _ hz) e uz
  have c := h.pivot ht oi hp
  have g := c.stem.grid (h.moveTarget ht oj) (h.size _ hz) (h.rep_size oi.1) uv f vz
  apply not_touch.mp
  intro b
  rcases (f.close_iff (h.size _ hz) c.next).mp b with d | i
  · rcases g.1 with j | j
    · exact c.stem.fresh.2 (d.symm.trans j ▸ c.within)
    exact no false (d.symm.trans j)
  rcases g.2 with j | j
  · exact no true (i.symm.trans j)
  exact c.beyond ((i.symm.trans j).symm ▸ c.stem.lost.1)

namespace Duel

theorem separate (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s o)
    (e : v ≠ w) : slot u p o ≠ slot u r o :=
  fun z => e (x.frame.slot_inj x.target x.right y.right o
    (x.swap.1.symm.trans (z.trans y.swap.1)))

theorem parallel (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s o)
    (e : v ≠ w) : slot u p (!o) = slot u r (!o) :=
  x.frame.slot_match x.left.1 x.first.1 y.first.1 o (x.separate y e)

theorem remote (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s o)
    (e : v ≠ w) : ∀ i, slot v q i ≠ slot t w i := by
  intro i
  by_cases a : i = o
  · subst i
    exact fun j => y.ne (x.frame.slot_inj x.target x.left y.right o
      (x.swap.2.1.symm.trans j))
  have b : i = !o := by cases i <;> cases o <;> simp_all
  rw [b]
  exact fun g => y.other ((x.parallel y e).symm.trans (x.swap.2.2.trans g))

theorem variable_pair (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s o)
    (e : v ≠ w) (a : Sits k F M v) (b : Sits k F M w) : False := by
  have h := x.frame
  have test := h.trial x.left.1 x.right.1 y.right.1 x.ne y.ne e x.link y.link (.inr (.inl a))
  have iq := a.only x.second.1
  have js := b.only y.second.1
  obtain ⟨B,hB,uB,wB,Br⟩ := h.gain test.swap x.left.1 y.right.1 x.right.1
    y.ne x.ne e.symm y.first.1 js y.touch
  have Bt : B ≠ t := fun z => hB.avoid x.right.1 (by simp [x.ne.symm,e])
    |> disjoint_tests (z.symm ▸ PrivateCover.rev x.right.2)
  have corner := y.exit_side hB.1 uB wB Br Bt
  have Bp : Avoid k B p := by
    apply not_touch.mp
    intro g
    have l := ((h.side_touch x.target x.left x.first hB.1 corner).mp g).2
    exact l.elim (fun f => y.ne (h.slot_inj x.target y.right x.left _ f).symm)
      fun f => y.other ((x.parallel y e).symm.trans f.symm)
  have Bw : B ≠ w := fun z => disjoint_tests uB (z.symm ▸ h.pk _ x.left.1 _ y.right.1 y.ne)
  obtain ⟨L,hL,vL,Lp,LB,j⟩ := h.gain_two test.swap x.left.1 y.right.1 x.right.1
    y.ne x.ne e.symm x.first.1 hB wB Bp Bw
    (fun r hr ar _ => disjoint_tests x.touch (flip (iq.2 r hr ▸ ar)))
  have Lt : L ≠ t := fun z => disjoint_tests (z.symm ▸ corner.touch (h.target_size x.target)) LB
  by_cases g : Touch k u L
  · exact disjoint_tests ((x.exit_side hL.1 g vL Lp Lt).same corner (h.size _ hL.1)) LB
  have wL := j.resolve_left g
  have Lv := h.grid_clear x.target x.right y.right e x.second hL.1 vL wL (x.remote y e) Lt
  have Lw := h.grid_clear x.target y.right x.right e.symm y.second hL.1 wL vL
    (y.remote x e.symm) Lt
  have L' : Scope k F M {v,w} L := by
    rw [show ({u,w,v} : Finset (Row α)) = {v,w,u} by ext; simp; grind only] at hL
    exact hL.without (flip (not_touch.mp g))
  have pr : p ≠ r := fun c => x.separate y e (c ▸ rfl)
  exact h.forbid x.right.1 y.right.1 L' (private_scope x.second.1 (by simp))
    (private_scope y.second.1 (by simp)) Lv Lw (x.no_extra y pr e)

end Duel

end PrivateCover.Full
