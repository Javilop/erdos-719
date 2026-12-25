module

public import Grid
import all PrivateDirections

/-! The same binary slot describes a move or a point of incidence. Slot false denotes deletion, true denotes insertion. -/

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

theorem Pivot.adjacent (x : Pivot t u p a b d e) (st : #t = k) (sz : #z = k)
    (y : Move t z i j) :
    Touch k z p ↔ (i = a ∨ i = d) ∧ (j = b ∨ j = e) := by
  constructor
  · intro l
    have m := contactTip sz (y.touch st) l (flip (x.avoids st)) (mem_sdiff.mpr y.fresh)
    refine ⟨?_,(x.outside y.fresh.2).mp m⟩
    by_contra ng
    exact x.ad (touch_only sz l (y.keep x.stem.lost.1 (fun s => ng (.inl s.symm)))
      x.aout (y.keep x.within (fun s => ng (.inr s.symm))) x.next.lost.2)
  · rintro ⟨a'|d',g⟩
    · apply touch_except sz d
      intro l lz ld
      rcases y.mem.mp lz with rfl | ⟨lt,li⟩
      · exact (x.outside y.fresh.2).mpr g
      exact (x.core lt).mpr ⟨a' ▸ li,ld⟩
    · apply touch_except sz a
      intro l lz la
      rcases y.mem.mp lz with rfl | ⟨lt,li⟩
      · exact (x.outside y.fresh.2).mpr g
      exact (x.core lt).mpr ⟨la,d' ▸ li⟩

variable [Nonempty α]

def slot (u v : Row α) (s : Bool) := if s then gone v u else gone u v

def OnSide (t u v z : Row α) (s : Bool) :=
  if s then Move t z (gone t v) (gone u t) else Move t z (gone t u) (gone v t)

def Swap (t u p v q : Row α) (s : Bool) :=
  slot u p s = slot t v s ∧ slot v q s = slot t u s ∧ slot u p (!s) = slot v q (!s)

variable {o l₁ l₂ : Bool}

theorem Swap.symm (h : Swap t u p v q o) : Swap t v q u p o :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem OnSide.flip (h : OnSide t u v z o) : OnSide t v u z (!o) := by
  cases o <;> exact h

theorem OnSide.touch (h : OnSide t u v z o) (s : #t = k) : Touch k t z := by
  cases o
  · exact Move.touch (show Move t z (gone t u) (gone v t) from h) s
  exact Move.touch (show Move t z (gone t v) (gone u t) from h) s

theorem OnSide.same (h : OnSide t u v z o) (g : OnSide t u w y o) (s : #z = k) :
    Touch k z y := by
  cases o
  · exact (Move.close_iff s (show Move t z (gone t u) (gone v t) from h)
      (show Move t y (gone t u) (gone w t) from g)).mpr (.inl rfl)
  exact (Move.close_iff s (show Move t z (gone t v) (gone u t) from h)
    (show Move t y (gone t w) (gone u t) from g)).mpr (.inr rfl)

theorem Frame.slot_inj (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (o : Bool) (a : slot t u o = slot t v o) : u = v := by
  cases o
  · exact h.holes ht oi oj a
  exact h.pins ht oi oj a

theorem Frame.slot_eq (h : Frame k F M) (oi : u ∈ M)
    (p' : Private k F M u p) (q' : Private k F M u q) (o : Bool)
    (a : slot u p o = slot u q o) (b : slot u p (!o) = slot u q (!o)) : p = q := by
  have g := h.movePrivate oi p'
  cases o <;> simp only [slot,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    at a b <;> rw [a,b] at g <;> exact g.same (h.movePrivate oi q')

theorem Frame.slot_match (h : Frame k F M) (oi : u ∈ M)
    (p' : Private k F M u p) (q' : Private k F M u q) (o : Bool)
    (a : slot u p o ≠ slot u q o) : slot u p (!o) = slot u q (!o) := by
  cases o
  · exact (h.matching oi p' q').resolve_left a
  exact (h.matching oi p' q').resolve_right a

theorem Frame.slot_exclude (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (ne : u ≠ v) (hp : Candidate k F M t u p) (o : Bool)
    (a : slot u p o = slot t v o) : slot u p (!o) ≠ slot t v (!o) := by
  have g := (h.pivot ht oi hp).exclude (h.rep_size oj.1) (h.moveTarget ht oj)
    (hp.1.2.2.2 _ oj.1 ne.symm)
  cases o
  · exact g a
  exact fun d => g d a

theorem Frame.side_touch (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (hp : Candidate k F M t u p) (hz : z ∈ F) (s : OnSide t v w z o) :
    Touch k z p ↔ (slot t v o = slot t u o ∨ slot t v o = slot u p o) ∧
      (slot t w (!o) = slot t u (!o) ∨ slot t w (!o) = slot u p (!o)) := by
  cases o
  · exact (h.pivot ht oi hp).adjacent (h.target_size ht) (h.size _ hz)
      (show Move t z (gone t v) (gone w t) from s)
  rw [and_comm]
  exact (h.pivot ht oi hp).adjacent (h.target_size ht) (h.size _ hz)
    (show Move t z (gone t w) (gone v t) from s)

end PrivateCover.Full
