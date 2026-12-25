module

public import Restrictions
import all PrivateDirections

/-! The two special forms in code coordinates. The designated single is always the one in the insertion slot. -/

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

structure SpecialAt (k : ℕ) (F M : Finset (Row α)) (t u p v q r w s : Row α) : Prop where
  A : Duel k F M t u p v q true
  B : Duel k F M t u r w s false
  distinct : p ≠ r
  J : Sits k F M v
  K : Sits k F M w
  full : ∀ a, Private k F M u a → a = p ∨ a = r
  scope : Scope k F M {u,v,w} t

def Special (k : ℕ) (F M : Finset (Row α)) (t v : Row α) :=
  ∃ u p q r w s, SpecialAt k F M t u p v q r w s

variable {o l₁ : Bool}

theorem Duel.pinned (x : Duel k F M t u p v q o) (a : Private k F M u z)
    (b : slot u z o = slot u p o) : Candidate k F M t u z := by
  refine ⟨a,not_touch.mp fun zt => ?_⟩
  have h := x.frame
  have f := h.movePrivate x.left.1 a
  have g := h.moveTarget x.target x.left
  have j := h.moveTarget x.target x.right
  have d := (f.close_iff (h.private_size a) g.reverse).mp zt
  have l := b.trans x.swap.1
  apply disjoint_tests _ (a.2.2.2 _ x.right.1 x.ne.symm)
  cases o
  · change gone u z = gone t v at l
    have e := d.resolve_left fun z => g.fresh.2 (l.symm.trans z ▸ j.lost.1)
    rw [e,l] at f
    exact ((g.stay_fresh f j.lost.1).close_iff (h.private_size a) j).mpr (.inl rfl)
  change gone z u = gone v t at l
  have e := d.resolve_right fun z => j.fresh.2 ((l.symm.trans z).symm ▸ g.lost.1)
  rw [e,l] at f
  exact ((g.stay_lost f j.fresh.2).close_iff (h.private_size a) j).mpr (.inr rfl)

theorem Duel.complete (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s (!o))
    (n : p ≠ r) (a : Private k F M u z) : Candidate k F M t u z := by
  by_cases e : slot u p o = slot u r o
  · have g : slot u p (!o) ≠ slot u r (!o) := fun j =>
      n (x.frame.slot_eq x.left.1 x.first.1 y.first.1 o e j)
    have b := x.frame.shared x.left.1 x.first.1 y.first.1 a g
    rw [Bool.not_not] at b
    exact x.pinned a b
  exact y.pinned a ((x.frame.shared x.left.1 x.first.1 y.first.1 a e).trans
    (x.frame.slot_match x.left.1 x.first.1 y.first.1 o e))

theorem Frame.block_duel (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (a : Candidate k F M t u p) (e : ¬ Clear k F M t u p) :
    ∃ v q o, Duel k F M t u p v q o ∧ Sits k F M v := by
  obtain ⟨v,q,b,n,g,l,y⟩ := by_contra fun ng => e ⟨a,ng⟩
  obtain ⟨o,x⟩ := h.duel ht oi b n a l y
  exact ⟨v,q,o,x,g⟩

theorem Duel.special (x : Duel k F M t u p v q true) (y : Duel k F M t u r w s false)
    (n : p ≠ r) (a : Sits k F M v) (b : Sits k F M w)
    (ng : ¬∃ z, Clear k F M t u z) : SpecialAt k F M t u p v q r w s := by
  have two : ∀ z, Candidate k F M t u z → z = p ∨ z = r := by
    intro z hz
    obtain ⟨_,_,_,g,j⟩ := x.frame.block_duel x.target x.left hz (fun c => ng ⟨z,c⟩)
    exact x.blocked_two y n a b g j
  exact ⟨x,y,n,a,b,fun _ e => two _ (x.complete y n e),x.three y (x.different y n a) n two a⟩

theorem Frame.stuck (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (a : Candidate k F M t u p) (b : Candidate k F M t u r) (n : p ≠ r)
    (ng : ¬∃ z, Clear k F M t u z) : ∃ v, Special k F M t v := by
  obtain ⟨v,q,o,x,f⟩ := h.block_duel ht oi a (fun c => ng ⟨p,c⟩)
  obtain ⟨w,s,l,y,g⟩ := h.block_duel ht oi b (fun c => ng ⟨r,c⟩)
  have e := x.opposing y n f g
  subst l
  cases o
  · exact ⟨w,_,_,_,_,_,_,y.special x n.symm g f ng⟩
  exact ⟨v,_,_,_,_,_,_,x.special y n f g ng⟩

end PrivateCover.Full
