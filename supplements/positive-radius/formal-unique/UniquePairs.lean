module

public import UniqueTables
import all PrivateDirections

/-! Local consequences of the universal single-position condition. Equal edge types close to triangles and a mixed centre has fixed directions. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

variable [Nonempty α] {Y : Scene 4 F M}


open _root_.PrivateCover.Full.Finite

theorem mixed (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w) :
    Y.lost u w = Y.tip v ∧ Y.drop w = Y.lost v u := by
  have n : v ≠ w := fun f => x.tips ((congrArg Y.tip f).trans y.2)
  have g := Y.move x.1.left
  obtain ⟨X,L,R,i,j,b⟩ := x.roles.place y.roles g.lost.1 g.fresh.2
  obtain ⟨r,d⟩ := runZoom validAB i j
  have h := b.hub x.1.left
  have m := h.row_A x b.left.head b.left.next b.right.head
  have p := h.row_B y b.otherLeft.head b.otherRight.head b.otherRight.next
  have e := mt (m.equal p).mpr n
  have l := board_three Y.frame h.central
    (h.named_A x b.left.head b.left.next b.right.head)
    (h.named_B y b.otherLeft.head b.otherRight.head b.otherRight.next)
  change Base 4 F M X (abBoard (mainMask 2 L) (L.getD 0 0) (R.getD 0 0) (R.getD 1 0)) at l
  simp only [exactAB,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at d
  have s := (d.resolve_right (fun k => outcome_ne (sound o l k) rfl)).resolve_left e
  exact ⟨(b.otherLeft.head.inj b.left.next).mp s.1,(b.otherRight.next.inj b.right.head).mp s.2⟩

theorem double_B (o : Opt F M) (x : TypeB Y u v) (y : TypeB Y u w) (n : v ≠ w) :
    TypeB Y v w ∧ Seen 4 F M u v w (Y.drop u) (Y.drop v) ∧
      Seen 4 F M u v w (Y.lost u v) (Y.lost v u) := by
  have g := Y.move x.1.left
  obtain ⟨X,L,R,i,j,b⟩ := x.roles.place y.roles g.lost.1 g.fresh.2
  obtain ⟨r,d⟩ := runZoom validBB i j
  have h := b.hub x.1.left
  have m := h.row_B x b.left.head b.right.head b.right.next
  have p := h.row_B y b.otherLeft.head b.otherRight.head b.otherRight.next
  have e := mt (m.equal p).mpr n
  have l := board_three Y.frame h.central
    (h.named_B x b.left.head b.right.head b.right.next)
    (h.named_B y b.otherLeft.head b.otherRight.head b.otherRight.next)
  let J := mainMask 1 L
  let T := bbBoard J (L.getD 0 0) (R.getD 0 0) (R.getD 1 0)
  change Base 4 F M X T at l
  have eq : space X T.positions = {u,v,w} := space_exact (C := centre J)
    (E := cardB J 4 8 16)
    (G := cardB J (L.getD 0 0) (R.getD 0 0) (R.getD 1 0)) h.rep m p
  simp only [exactBB,Bool.or_eq_true,beq_iff_eq] at d
  have z := sound o l (d.resolve_left e)
  split at z
  next j =>
    have c := j.imp (b.otherLeft.head.inj b.left.head).mp
      (b.otherRight.head.inj b.right.head).mp
    have t : Touch 4 (Y.P v) (Y.P w) :=
      (Move.close_iff (Y.frame.private_size x.1.q) x.1.move y.1.move).mpr
        (c.imp Eq.symm Eq.symm)
    obtain ⟨_,m',k'⟩ := z
    rw [List.mem_singleton.mp m'] at k'
    rw [Seen,Seen,←eq]
    exact ⟨⟨o.adjacent Y x.1.v_mem y.1.v_mem n t,y.2.trans x.2.symm⟩,
      named_change (T := T) h.rep h.drop b.right.next g.lost.1 x.drop_out
        (k' _ List.mem_cons_self),
      named_change (T := T) h.rep b.left.head b.right.head x.1.pivot.within
        x.1.pivot.beyond (k' _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  exact False.elim (outcome_ne z rfl)

theorem base_AA (x : TypeA Y u v) (y : TypeA Y u w) (n : v ≠ w) :
    Y.base u = {Y.lost u v,Y.tip v,Y.tip w} := by
  symm
  obtain ⟨a,_,b⟩ := x.separate y n
  apply eq_of_subset_of_card_le
  · exact insert_subset x.1.in_base (insert_subset x.in_base (singleton_subset_iff.mpr y.in_base))
  rw [Y.base_size x.1.left,three_size x.1.diff.symm b a]

theorem same_loss (x : TypeA Y u v) (y : TypeA Y u w) (n : v ≠ w) :
    Y.lost u v = Y.lost u w := by
  have h := y.1.in_base
  rw [base_AA x y n,mem_insert,mem_insert,mem_singleton] at h
  exact (h.resolve_right (fun g =>
    g.elim (x.distinct y).symm y.1.diff.symm)).symm

theorem double_A (o : Opt F M) (x : TypeA Y u v) (y : TypeA Y u w) (n : v ≠ w) :
    TypeA Y v w := by
  have t := (Move.close_iff (Y.frame.private_size x.1.q) x.1.move y.1.move).mpr
    (.inl (same_loss x y n))
  exact ⟨o.adjacent Y x.1.v_mem y.1.v_mem n t,y.2.trans x.2.symm⟩

theorem no_third_A (x : TypeA Y u v) (y : TypeA Y u w) (n : v ≠ w) (z : TypeA Y u p) :
    p = v ∨ p = w := by
  have i := z.in_base
  rw [base_AA x y n,mem_insert,mem_insert,mem_singleton] at i
  exact (i.resolve_left (z.distinct x)).imp (z.tip_inj x) (z.tip_inj y)

end PrivateCover.Full.Unique
