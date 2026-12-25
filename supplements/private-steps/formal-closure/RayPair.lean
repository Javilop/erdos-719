module

public import Hub
import all PrivateDirections

/-! Consequences at two A neighbours and at two B neighbours. -/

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

variable {Y : Scene k F M}

open _root_.PrivateCover.Full.Finite

theorem TypeA.separate (x : TypeA Y u v) (y : TypeA Y u w) (n : v ≠ w) :
    Y.tip v ≠ Y.tip w ∧ Y.tip v ≠ Y.lost u w ∧ Y.lost u v ≠ Y.tip w := by
  have g := Y.move x.1.left
  obtain ⟨X,L,R,i,j,b⟩ := x.roles.place y.roles g.lost.1 g.fresh.2
  obtain ⟨r,d⟩ := zoom_ok checkedAA i j
  have h := b.hub x.1.left
  have m := h.row_A x b.left.head b.left.next b.right.head
  have p := h.row_A y b.otherLeft.head b.otherLeft.next b.otherRight.head
  have e := mt (m.equal p).mpr n
  have l := board_three Y.frame h.central
    (h.named_A x b.left.head b.left.next b.right.head)
    (h.named_A y b.otherLeft.head b.otherLeft.next b.otherRight.head)
  change Base k F M X (aaBoard (mainMask 2 L) (L.getD 0 0) (L.getD 1 0) (R.getD 0 0)) at l
  simp only [aa,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at d
  obtain ⟨⟨a,c⟩,s⟩ := (d.resolve_right (fun g => l.refute g)).resolve_left e
  exact ⟨mt (b.left.next.inj b.otherLeft.next).mpr a,
    mt (b.left.next.inj b.otherLeft.head).mpr c,mt (b.left.head.inj b.otherLeft.next).mpr s⟩

theorem TypeB.holes (x : TypeB Y u v) (a : i ∈ Y.base u) :
    i ∈ v ↔ i ≠ Y.lost u v := by
  obtain ⟨j,l⟩ := Y.base_mem.mp a
  have g := x.1.pivot
  have d : i ≠ Y.tip v := fun q => (Y.move x.1.left).fresh.2 (q.trans x.2 ▸ j)
  have f : i ≠ Y.drop v := fun q => x.drop_out (q ▸ j)
  exact ⟨fun b => ((g.core j).mp ((Y.move x.1.right).keep b f)).2,
    fun b => (Y.move x.1.right).reverse.keep ((g.core j).mpr ⟨l,b⟩) d⟩

def replaceRow (u : Row α) (a b : α) := insert b (u.erase a)

structure Forced (Y : Scene k F M) (u v w : Row α) : Prop where
  apart1 : Y.drop v ≠ Y.lost w u
  apart2 : Y.lost v u ≠ Y.drop w
  rowD : Scope k F M {u,v,w} (replaceRow u (Y.drop u) (Y.drop w))
  rowC : Scope k F M {u,v,w} (replaceRow u (Y.lost u w) (Y.lost w u))
  rowJ : Y.lost w u = Y.lost v u →
    Scope k F M {u,v,w} (replaceRow v (Y.lost u w) (Y.lost u v))

theorem TypeB.forced (x : TypeB Y u v) (y : TypeB Y u w) (n : v ≠ w) :
    Y.drop v ≠ Y.drop w ∧ (Y.lost u v ≠ Y.lost u w → Forced Y u v w) := by
  have g := Y.move x.1.left
  obtain ⟨X,L,R,i,j,b⟩ := x.roles.place y.roles g.lost.1 g.fresh.2
  obtain ⟨r,d⟩ := zoom_ok checkedBB i j
  have h := b.hub x.1.left
  have m := h.row_B x b.left.head b.right.head b.right.next
  have p := h.row_B y b.otherLeft.head b.otherRight.head b.otherRight.next
  have e := mt (m.equal p).mpr n
  have l := board_three Y.frame h.central
    (h.named_B x b.left.head b.right.head b.right.next)
    (h.named_B y b.otherLeft.head b.otherRight.head b.otherRight.next)
  let T := bbBoard (mainMask 1 L) (L.getD 0 0) (R.getD 0 0) (R.getD 1 0)
  change Base k F M X T at l
  have eq : space X T.positions = {u,v,w} := space_exact (C := centre (mainMask 1 L))
    (E := cardB (mainMask 1 L) 4 8 16)
    (G := cardB (mainMask 1 L) (L.getD 0 0) (R.getD 0 0) (R.getD 1 0)) h.rep m p
  simp only [bb,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at d
  rcases d with d|d
  · obtain ⟨q,f⟩ := d.resolve_left e
    exact ⟨mt (b.right.next.inj b.otherRight.next).mpr q,
      fun z => False.elim (z ((b.left.head.inj b.otherLeft.head).mp f))⟩
  have f := l.sound d
  by_cases a : 16 != R.getD 1 0 && 16 != R.getD 0 0 && 8 != R.getD 1 0
  swap
  · exact False.elim (outcome_ne f (by rw [branches,ite_eq_right a]))
  rw [branches,ite_eq_left a] at d
  have known := l.force d
  simp only [Bool.and_eq_true,bne_iff_ne] at a
  refine ⟨mt (b.right.next.inj b.otherRight.next).mpr a.1.1,fun z =>
    ⟨mt (b.right.next.inj b.otherRight.head).mpr a.1.2,
    mt (b.right.head.inj b.otherRight.next).mpr a.2,?_,?_,?_⟩⟩
  · rw [←eq]
    exact named_change (T := T) h.rep h.drop b.otherRight.next g.lost.1 y.drop_out
      (known _ (by simp [branchRows]))
  · rw [←eq]
    exact named_change (T := T) h.rep b.otherLeft.head b.otherRight.head
      y.1.pivot.within y.1.pivot.beyond (known _ (by simp [branchRows]))
  intro t
  rw [←eq]
  have t' : R.getD 0 0 = 8 := (b.otherRight.head.inj b.right.head).mpr t
  exact named_change (T := T) m b.otherLeft.head b.left.head
    ((x.holes y.1.in_base).mpr z.symm)
    (fun g => (x.holes x.1.in_base).mp g rfl)
    (known _ (by rw [branchRows,ite_eq_left (beq_iff_eq.mpr t')]
                 exact List.mem_append.mpr (.inr List.mem_cons_self)))

end PrivateCover.Full
