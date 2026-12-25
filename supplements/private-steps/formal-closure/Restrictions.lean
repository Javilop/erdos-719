module

public import Secondary
import all PrivateDirections

/-! If a two-option list is blocked by two positions including a single, these three are all the owners. -/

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

variable {o l₁ l₂ : Bool}

namespace Duel

theorem three (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (e : v ≠ w) (n : p ≠ r) (two : ∀ a, Candidate k F M t u a → a = p ∨ a = r)
    (a : Sits k F M v) : Scope k F M {u,v,w} t := by
  have h := x.frame
  have test := h.trial x.left.1 x.right.1 y.right.1 x.ne y.ne e x.link y.link (.inr (.inl a))
  have g : Trial k F M v w u := test.symm.swap
  obtain ⟨z,hz,uz,zq,zs,seen⟩ := h.gain_two g x.right.1 y.right.1 x.left.1 e
    x.ne.symm y.ne.symm x.second.1 (private_scope y.second.1 (by simp))
    y.second.1.2.2.1 (flip (x.no_extra y n e)) (private_ne y.right.1 y.second.1).symm
    fun _ => x.no_old y e n two
  rw [show ({v,w,u} : Finset (Row α)) = {u,v,w} by ext; simp; grind only] at hz
  by_cases zt : z = t
  · exact zt ▸ hz
  by_cases j : Touch k v z
  · have l : ¬Touch k w z := fun wz => zt
      (h.triple_row x.target x.left x.right y.right x.ne y.ne e hz.1 uz j wz)
    exact False.elim (x.corner y e n (hz.without (flip (not_touch.mp l))) uz j zq zs zt)
  rw [pair_comm v w] at hz
  exact False.elim (y.corner x e.symm n.symm (hz.without (flip (not_touch.mp j))) uz
    (seen.resolve_left j) zs zq zt)

theorem different (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (n : p ≠ r) (a : Sits k F M v) : v ≠ w := by
  intro e
  subst w
  obtain rfl := a.unique x.second.1 y.second.1
  exact n (x.frame.per_opponent x.target x.left x.right x.ne x.first y.first x.second
    x.touch y.touch)

theorem opposing (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (n : p ≠ r) (a : Sits k F M v) (b : Sits k F M w) : l₁ = !o := by
  apply different_slot
  rintro rfl
  exact x.variable_pair y (x.different y n a) a b

theorem blocked_two {t' : Row α} (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (n : p ≠ r) (a : Sits k F M v) (b : Sits k F M w)
    (z : Duel k F M t u H t' R l₂) (c : Sits k F M t') : H = p ∨ H = r := by
  by_cases g : H = p
  · exact .inl g
  right
  by_contra ng
  have d := x.opposing y n a b
  have f := x.opposing z (Ne.symm g) a c
  subst l₁
  have l := y.opposing z (Ne.symm ng) b c
  rw [f,Bool.not_not] at l
  cases o <;> contradiction

theorem fixed_word (x : Duel k F M t u p v q o) (a : Sits k F M v)
    (hg : slot u r o = slot u p o) :
    ∃ i ∈ wordOf k M t u r, Mark k F M t u i := by
  refine ⟨gone t v,?_,p,v,q,x.first,x.block a,rfl⟩
  apply Code.mem_word.mpr
  have s := hg.trans x.swap.1
  cases o
  · exact .inr (.inl s.symm)
  change gone r u = gone v t at s
  exact .inr (.inr ((x.frame.encoded x.target x.right).symm.trans
    (congrArg (encode k M t) s.symm)))

theorem marker (x : Duel k F M t u p v q o) (y : Duel k F M t u r w s l₁)
    (n : p ≠ r) (a : Sits k F M v) (b : Sits k F M w)
    (hz : Candidate k F M t u z) : ∃ i ∈ wordOf k M t u z, Mark k F M t u i := by
  have d := x.opposing y n a b
  subst l₁
  by_cases g : slot u p o = slot u r o
  · have f := x.open_slot y (x.different y n a) n g
    have d := x.frame.shared x.left.1 y.first.1 x.first.1 hz.1 f
    rw [Bool.not_not] at d
    exact x.fixed_word a (d.trans g.symm)
  exact y.fixed_word b ((x.frame.shared x.left.1 x.first.1 y.first.1 hz.1 g).trans
    (x.frame.slot_match x.left.1 x.first.1 y.first.1 o g))

end Duel

end PrivateCover.Full
