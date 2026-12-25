module

public import Moves
import all PrivateDirections

/-! Collision criteria and two-coordinate descriptions relative to one target. -/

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

theorem Frame.conflict (h : Frame k F M) (ht : Target F M t)
    {P : Row α → Row α} (g : ∀ u, Own k M t u → Candidate k F M t u (P u)) :
    ∃ u v, Own k M t u ∧ Own k M t v ∧ u ≠ v ∧ Touch k (P u) (P v) := by
  obtain ⟨i,j,a,b,c,d,e,f⟩ :=
    inevitable h.size h.sub h.pk h.mx ht.1 (P := P) (fun u x y => g u ⟨x,y⟩)
  exact ⟨i,j,⟨a,d⟩,⟨b,e⟩,c,f⟩

theorem private_owner (g : Private k F M u p) (o : Own k M p v) : v = u := by
  by_contra e
  exact disjoint_tests (rev o.2) (g.2.2.2 _ o.1 e)

theorem Frame.close (h : Frame k F M) (p' : Private k F M u p)
    (q' : Private k F M u q) : Touch k p q := by
  by_contra n
  obtain ⟨_,_,a,b,c,_⟩ := h.conflict (t := q) ⟨q'.1,q'.2.1⟩ (P := fun _ => p)
    fun _ e => ⟨(private_owner q' e).symm ▸ p',not_touch.mp n⟩
  exact c ((private_owner q' a).trans (private_owner q' b).symm)

theorem Move.close_iff (hs : #p = k) (v : Move u p d e) (w : Move u q f g) :
    Touch k p q ↔ d = f ∨ e = g := by
  constructor
  · intro j
    by_cases dh : d = f
    · exact .inl dh
    right
    by_contra eg
    have d1 := v.keep w.lost.1 (Ne.symm dh)
    have d2 : e ∉ q := fun b => (w.mem.mp b).elim eg fun c => v.fresh.2 c.1
    exact v.fresh.2 ((touch_only hs j v.fresh.1 d2 d1 w.lost.2).symm ▸ w.lost.1)
  · rintro (rfl | rfl)
    · apply touch_except hs e
      intro i hi ie
      exact w.mem.mpr (.inr ((v.mem.mp hi).resolve_left ie))
    · apply touch_except hs f
      intro i hi ie
      exact w.mem.mpr ((v.mem.mp hi).imp_right fun z => ⟨z.1,ie⟩)

structure Pivot (t u p : Row α) (a b d e : α) : Prop where
  stem : Move t u a b
  next : Move u p d e
  within : d ∈ t
  beyond : e ∉ t

theorem Move.pivot (hs : #p = k) (v : Move t u a b) (w : Move u p d e)
    (avoid : Avoid k p t) : Pivot t u p a b d e := by
  have b1 := v.fresh
  have e1 := w.fresh
  constructor
  · exact v
  · exact w
  · rcases v.mem.mp w.lost.1 with h | h
    · subst d
      apply False.elim
      apply disjoint_tests _ avoid
      exact touch_except hs e fun _ hi ne => v.reverse.keep (w.reverse.keep hi ne)
        fun z => w.lost.2 (z ▸ hi)
    exact h.1
  · intro et
    apply disjoint_tests _ avoid
    apply touch_except hs b
    intro i hi ib
    rcases w.mem.mp hi with rfl | ⟨j,_⟩
    · exact et
    exact v.reverse.keep j ib

theorem Pivot.ad (h : Pivot t u p a b d e) : a ≠ d :=
  fun x => h.stem.lost.2 (x.symm ▸ h.next.lost.1)
theorem Pivot.be (h : Pivot t u p a b d e) : b ≠ e :=
  fun x => h.next.fresh.2 (x ▸ h.stem.fresh.1)
theorem Pivot.bin (h : Pivot t u p a b d e) : b ∈ p :=
  h.next.keep h.stem.fresh.1 fun x => h.stem.fresh.2 (x.symm ▸ h.within)
theorem Pivot.aout (h : Pivot t u p a b d e) : a ∉ p :=
  fun s => h.stem.lost.2 (h.next.reverse.keep s fun z => h.beyond (z ▸ h.stem.lost.1))

theorem Pivot.core (h : Pivot t u p a b d e) (y : i ∈ t) :
    i ∈ p ↔ i ≠ a ∧ i ≠ d := by
  exact ⟨fun z => ⟨fun e => h.aout (e ▸ z),fun e => h.next.lost.2 (e ▸ z)⟩,
    fun z => h.next.keep (h.stem.keep y z.1) z.2⟩

theorem Pivot.outside (h : Pivot t u p a b d e) (y : i ∉ t) :
    i ∈ p ↔ i = b ∨ i = e := by
  constructor
  · intro z
    rcases h.next.mem.mp z with rfl | j
    · exact .inr rfl
    · exact .inl ((h.stem.mem.mp j.1).resolve_right (fun k => y k.1))
  · rintro (rfl | rfl)
    · exact h.bin
    · exact h.next.fresh.1

theorem Pivot.avoids (h : Pivot t u p a b d e) (s : #t = k) : Avoid k p t :=
  flip (avoid_of_two s h.stem.lost.1 h.within h.aout h.next.lost.2 h.ad)

theorem Pivot.exclude (h : Pivot t u p a b d e) (s : #v = k) (v' : Move t v i j)
    (a' : Avoid k p v) : d = i → e ≠ j := by
  rintro rfl rfl
  apply disjoint_tests _ (flip a')
  apply touch_except s a
  intro l hl la
  rcases v'.mem.mp hl with rfl | ⟨lt,ld⟩
  · exact h.next.fresh.1
  exact (h.core lt).mpr ⟨la,ld⟩

variable [Nonempty α]

theorem Frame.pivot (h : Frame k F M) (ht : Target F M t) (v : Own k M t u)
    (a : Candidate k F M t u p) :
    Pivot t u p (gone t u) (gone u t) (gone u p) (gone p u) :=
  (h.moveTarget ht v).pivot (h.private_size a.1) (h.movePrivate v.1 a.1) a.2

theorem Frame.holes (h : Frame k F M) (ht : Target F M t) (x : Own k M t u)
    (y : Own k M t v) (e : gone t u = gone t v) : u = v := by
  by_contra b
  exact disjoint_tests (((h.moveTarget ht x).close_iff (h.rep_size x.1)
    (h.moveTarget ht y)).mpr (.inl e)) (h.pk _ x.1 _ y.1 b)

theorem Frame.pins (h : Frame k F M) (ht : Target F M t) (x : Own k M t u)
    (y : Own k M t v) (e : gone u t = gone v t) : u = v := by
  by_contra b
  exact disjoint_tests (((h.moveTarget ht x).close_iff (h.rep_size x.1)
    (h.moveTarget ht y)).mpr (.inr e)) (h.pk _ x.1 _ y.1 b)

theorem Frame.matching (h : Frame k F M) (hu : u ∈ M)
    (p' : Private k F M u p) (q' : Private k F M u q) :
    gone u p = gone u q ∨ gone p u = gone q u :=
  ((h.movePrivate hu p').close_iff (h.private_size p')
    (h.movePrivate hu q')).mp (h.close p' q')

end PrivateCover.Full
