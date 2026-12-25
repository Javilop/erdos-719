module

public import Envelopes
import all PrivateDirections

/-! Failure of a purchase omitting one base point forces the corresponding partner and a private row there. -/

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

theorem Double.partner (l : Double k F M u p q) (h : Frame k F M)
    (ht : Target F M t) (oi : Own k M t u)
    (f : gone u t ≠ gone u p) (e : gone t u = gone p u) (ng : ¬Supplies k F M t u) :
    ∃ v, Partner k F M (coverRow u p q) (gone u p) (gone u t) u v := by
  have y : Candidate k F M t u q := by
    refine ⟨l.2.1,not_touch.mp fun g => ?_⟩
    rcases (h.near_slot ht oi l.2.1).mp g with z | z
    · exact f (z.symm.trans l.2.2.2.1.symm)
    exact l.distinct h oi.1 (e.symm.trans z.symm)
  have ex : ∃ v z o, Duel k F M t u q v z o := by
    by_contra n
    apply ng
    exact .inl ⟨_,y,fun _ ov a _ b => not_touch.mp fun g =>
      n ⟨_,_,h.duel ht oi ov a y b g⟩⟩
  obtain ⟨v,z,o,g⟩ := ex
  have x := (h.moveTarget ht oi).reverse
  have m := h.movePrivate oi.1 l.1
  have i := h.moveTarget ht g.right
  have a := g.swap
  cases o
  · rw [← e] at m
    have d : gone u q = gone t v := a.1
    have j := x.lock_tip m f
    have t' := (j.close_iff (h.private_size l.1) i).mpr (.inl (l.2.2.2.1.trans d))
    exact False.elim (disjoint_tests t' (l.1.2.2.2 _ g.right.1 g.ne.symm))
  have pin : gone q u = gone v t := a.1
  have next : gone z v = gone u t := a.2.1
  have d : gone u q = gone v z := a.2.2
  refine ⟨v,g.right.1,g.ne,?_,z,g.second.1,?_⟩
  · intro j jv
    simp only [coverRow,mem_insert]
    rcases i.mem.mp jv with j' | ⟨jt,_⟩
    · exact .inr (.inl (j'.trans pin.symm))
    rcases x.mem.mp jt with j' | ju
    · exact .inl (j'.trans e)
    exact .inr (.inr ju.1)
  have w := h.movePrivate g.right.1 g.second.1
  rwa [next,← d,← l.2.2.2.1] at w

theorem Double.either_partner (l : Double k F M u p q) (h : Frame k F M)
    (ht : Target F M t) (oi : Own k M t u)
    (f : gone u t ≠ gone u p) (ng : ¬Supplies k F M t u) :
    ∃ v, Partner k F M (coverRow u p q) (gone u p) (gone u t) u v := by
  by_cases e : gone t u = gone p u
  · exact l.partner h ht oi f e ng
  have g : gone u t ≠ gone u q := fun c => f (c.trans l.2.2.2.1.symm)
  by_cases e' : gone t u = gone q u
  · have j := l.symm.partner h ht oi g e' ng
    rw [show coverRow u q p = coverRow u p q from insert_comm _ _ _,← l.2.2.2.1] at j
    exact j
  exact False.elim (ng (.inr ⟨_,_,⟨l.1,not_touch.mp fun z =>
      ((h.near_slot ht oi l.1).mp z).elim f.symm (Ne.symm e)⟩,⟨l.2.1,not_touch.mp fun z =>
      ((h.near_slot ht oi l.2.1).mp z).elim g.symm (Ne.symm e')⟩,l.2.2.1⟩))

theorem Frame.hard_partner (h : Frame k F M) (i : u ∈ hard k F M)
    (x : Double k F M u p q) (c : b ∈ u) (f : b ≠ gone u p) :
    ∃ v, Partner k F M (coverRow u p q) (gone u p) b u v := by
  by_contra n
  obtain ⟨y,g⟩ := mem_hard.mp i
  have s := h.rep_size (mem_rich.mp y).1
  have m := h.rank
  have cost := card_erase_add_one c
  apply g
  refine ⟨buys u (u.erase b),buy_sub (erase_subset _ _) s,card_image_le.trans (by omega),
    buy_rep (card_pos.mp (by omega)),?_,
    fun _ _ _ l _ _ _ => buy_present (mem_erase.mpr
      ⟨fun g => f (g.symm.trans (x.slots l)),(h.movePrivate (mem_rich.mp y).1 l).lost.1⟩),
    fun _ _ =>
      ⟨b,c,fun _ a l => buy_present (mem_erase.mpr ⟨l,a⟩)⟩⟩
  intro t ht oi miss
  by_contra ng
  have z := (h.moveTarget ht oi).reverse
  have eq : gone u t = b := by_contra fun e =>
    miss (z.hit (buy_present (mem_erase.mpr ⟨e,z.lost.1⟩)))
  have j := x.either_partner h ht oi (eq.symm ▸ f) ng
  rw [eq] at j
  exact n j

theorem Frame.hard_books (h : Frame k F M) (i : u ∈ hard k F M) :
    ∃ H d, Book k F M H d u ∧ ∃ v, v ≠ u ∧ Book k F M H d v := by
  obtain ⟨p,q,x⟩ := h.hard_twin i
  have m := x.book h (mem_rich.mp (mem_hard.mp i).1).1
  exact ⟨_,_,m,m.companion h (fun _ c f => h.hard_partner i x c f)⟩

end PrivateCover.Full
