module

public import Pairs
import all PrivateDirections

/-! Two distinct owners clash exactly by swapping their tags in one of two slots. -/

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

def Swaps (a b d e i j f g : α) : Prop :=
  (e = j ∧ g = b ∧ d = f) ∨ (d = i ∧ f = a ∧ e = g)

theorem Pivot.common_tip (x : Pivot t u p a b d e) (y : Pivot t v q i j f g)
    (sp : #p = k) (touch : Touch k p q) (ne : b ≠ j) (holes : a ≠ i)
    (eg : e = g) : d = i := by
  have bq : b ∉ q := fun h =>
    ((y.outside x.stem.fresh.2).mp h).elim ne (fun bg => x.be (bg.trans eg.symm))
  by_contra n
  have ip := (x.core y.stem.lost.1).mpr ⟨holes.symm, Ne.symm n⟩
  have bi := touch_only sp touch x.bin bq ip y.aout
  exact x.stem.fresh.2 (bi.symm ▸ y.stem.lost.1)

theorem Pivot.swaps (x : Pivot t u p a b d e) (y : Pivot t v q i j f g)
    (su : #u = k) (sv : #v = k) (sp : #p = k) (sq : #q = k)
    (ne : b ≠ j) (holes : a ≠ i)
    (pv : Avoid k p v) (qu : Avoid k q u) (touch : Touch k p q) :
    Swaps a b d e i j f g := by
  by_cases eg : e = g
  · exact .inr ⟨x.common_tip y sp touch ne holes eg,
      y.common_tip x sq (rev touch) ne.symm holes.symm eg.symm,eg⟩
  have eq := contactTip sp (x.next.touch su) touch (flip qu) (mem_sdiff.mpr x.next.fresh)
  have gp := contactTip sq (y.next.touch sv) (rev touch) (flip pv) (mem_sdiff.mpr y.next.fresh)
  have ej := ((y.outside x.beyond).mp eq).resolve_right eg
  have gb := ((x.outside y.beyond).mp gp).resolve_right (Ne.symm eg)
  have ip := (x.core y.stem.lost.1).mpr ⟨holes.symm,
    fun id => x.exclude sv y.stem pv id.symm ej⟩
  refine .inl ⟨ej,gb,?_⟩
  by_contra n
  have fp := (x.core y.within).mpr ⟨fun fa => y.exclude su x.stem qu fa gb,Ne.symm n⟩
  exact y.ad (touch_only sp touch ip y.aout fp y.next.lost.2)

theorem Pivot.meet (x : Pivot t u p a b d e) (y : Pivot t v q i j f g)
    (sp : #p = k) (z : Swaps a b d e i j f g) : Touch k p q := by
  rcases z with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · apply touch_except sp i
    intro l lh li
    by_cases lt : l ∈ t
    · exact (y.core lt).mpr ⟨li,((x.core lt).mp lh).2⟩
    exact (y.outside lt).mpr (((x.outside lt).mp lh).symm)
  · apply touch_except sp b
    intro l lh lb
    by_cases lt : l ∈ t
    · exact (y.core lt).mpr (((x.core lt).mp lh).symm)
    exact (y.outside lt).mpr (.inr (((x.outside lt).mp lh).resolve_left lb))

variable [Nonempty α]

theorem Frame.crossing (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (ne : u ≠ v) (hp : Candidate k F M t u p)
    (hq : Candidate k F M t v q) :
    Touch k p q ↔ Swaps (gone t u) (gone u t) (gone u p) (gone p u)
        (gone t v) (gone v t) (gone v q) (gone q v) := by
  have x := h.pivot ht oi hp
  have y := h.pivot ht oj hq
  exact ⟨x.swaps y (h.rep_size oi.1) (h.rep_size oj.1) (h.private_size hp.1)
    (h.private_size hq.1) (fun z => ne (h.pins ht oi oj z))
    (fun z => ne (h.holes ht oi oj z)) (hp.1.2.2.2 _ oj.1 ne.symm)
    (hq.1.2.2.2 _ oi.1 ne), x.meet y (h.private_size hp.1)⟩

end PrivateCover.Full
