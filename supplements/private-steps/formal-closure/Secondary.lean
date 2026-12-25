module

public import Variable
import all PrivateDirections

/-! A varying contact meets every extra private row. A fixed contact cannot be the only one. -/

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

theorem different_slot (f : o ≠ l₁) : l₁ = !o := by
  cases l₁ <;> cases o <;> simp_all

theorem Frame.shared (h : Frame k F M) (a : u ∈ M) (hp : Private k F M u p)
    (hr : Private k F M u r) (hz : Private k F M u z)
    (b : slot u p o ≠ slot u r o) : slot u z (!o) = slot u p (!o) := by
  by_cases e : slot u z o = slot u p o
  · have c := h.slot_match a hz hr o (fun j => b (e.symm.trans j))
    exact c.trans (h.slot_match a hp hr o b).symm
  exact h.slot_match a hz hp o e

namespace Duel

theorem transfer (x : Duel k F M t u p v q o) (hz : Private k F M u z)
    (g : slot u z (!o) = slot u p (!o)) (zt : Touch k z t) : Touch k z q := by
  have h := x.frame
  have c := h.pivot x.target x.left x.first
  have i := h.pivot x.target x.right x.second
  have m := h.movePrivate x.left.1 hz
  have l := (m.close_iff (h.private_size hz) c.stem.reverse).mp zt
  have s := x.swap
  cases o
  · change gone z u = gone p u at g
    have d := l.resolve_right (fun k => c.beyond ((g.symm.trans k).symm ▸ c.stem.lost.1))
    rw [d] at m
    have b := c.stem.stay_lost m (g.symm ▸ c.beyond)
    exact (i.adjacent (h.target_size x.target) (h.private_size hz) b).mpr
      ⟨.inr s.2.1.symm,.inr (g.trans s.2.2)⟩
  change gone u z = gone u p at g
  have d := l.resolve_left (fun k => c.stem.fresh.2 (g.symm.trans k ▸ c.within))
  rw [d] at m
  have b := c.stem.stay_fresh m (g.symm ▸ c.within)
  exact (i.adjacent (h.target_size x.target) (h.private_size hz) b).mpr
    ⟨.inr (g.trans s.2.2),.inr s.2.1.symm⟩

theorem flip_slot (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (e : v ≠ w) (g : slot u p o = slot u r o) : l₁ = !o := by
  apply different_slot
  rintro rfl
  exact x.separate y e g

theorem open_slot (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (e : v ≠ w) (n : p ≠ r) (g : slot u p o = slot u r o) :
    slot u r l₁ ≠ slot u p l₁ := by
  rw [x.flip_slot y e g]
  exact fun b => n (x.frame.slot_eq x.left.1 x.first.1 y.first.1 o g b.symm)

theorem no_old (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (e : v ≠ w) (n : p ≠ r) (two : ∀ a, Candidate k F M t u a → a = p ∨ a = r)
    (hz : Private k F M u z) (zq : Avoid k z q) (zs : Avoid k z s) : False := by
  by_cases c : Touch k z t
  · by_cases g : slot u p o = slot u r o
    · have h := x.open_slot y e n g
      exact disjoint_tests (y.transfer hz (x.frame.shared x.left.1 y.first.1 x.first.1 hz h) c) zs
    exact disjoint_tests (x.transfer hz (x.frame.shared x.left.1 x.first.1 y.first.1 hz g) c) zq
  rcases two z ⟨hz,not_touch.mp c⟩ with rfl | rfl
  · exact disjoint_tests x.touch zq
  exact disjoint_tests y.touch zs

theorem corner (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (e : v ≠ w) (n : p ≠ r) (hz : Scope k F M {u,v} z)
    (uz : Touch k u z) (vz : Touch k v z)
    (zq : Avoid k z q) (zs : Avoid k z s) (zt : z ≠ t) : False := by
  have side := x.rev.exit_side hz.1 vz uz zq zt
  have h := x.frame
  have zr : Touch k z r := by
    by_contra ng
    exact h.forbid x.left.1 x.right.1 hz (private_scope y.first.1 (by simp))
      (private_scope x.second.1 (by simp)) (not_touch.mp ng) zq (x.other_clear y.first n)
  have f := ((h.side_touch x.target x.left y.first hz.1 side).mp zr).1
  have g := x.swap.1.trans (f.resolve_left
    (fun j => x.ne (h.slot_inj x.target x.right x.left o j).symm))
  have a := x.flip_slot y e g
  subst l₁
  apply disjoint_tests _ zs
  apply (h.side_touch x.target y.right y.second hz.1 side).mpr
  have b := y.swap.2.2
  rw [Bool.not_not] at b
  exact ⟨.inr ((x.swap.1.symm.trans g).trans b),.inr y.swap.2.1.symm⟩

end Duel

end PrivateCover.Full
