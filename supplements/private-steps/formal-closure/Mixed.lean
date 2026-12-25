module

public import RayPair
import all PrivateDirections

/-! Exact witnesses in the mixed forms. Here the A arm is listed first. -/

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

def Seen (k : ℕ) (F M : Finset (Row α)) (u v w : Row α) (a b : α) : Prop :=
  Scope k F M {u,v,w} (replaceRow u a b)

def CaseOne (Y : Scene k F M) (u v w : Row α) :=
  Seen k F M u v w (Y.drop u) (Y.drop w) ∧
  Seen k F M u v w (Y.lost u v) (Y.tip u)

def CaseTwo (Y : Scene k F M) (u v w : Row α) :=
  Seen k F M u v w (Y.tip v) (Y.tip u) ∧
  Seen k F M u v w (Y.lost u v) (Y.lost v u) ∧
    ((Seen k F M u v w (Y.drop u) (Y.lost w u) ∧
      Seen k F M u v w (Y.lost u w) (Y.drop w)) ∨
     (Seen k F M u v w (Y.drop u) (Y.drop w) ∧
      Seen k F M u v w (Y.lost u w) (Y.lost w u)))

def CaseThree (Y : Scene k F M) (u v w : Row α) :=
  Y.lost u w ≠ Y.lost u v ∧ Y.drop w = Y.lost v u ∧
    (Seen k F M u v w (Y.lost u v) (Y.lost v u) ∨
     Seen k F M u v w (Y.tip v) (Y.lost v u))

def Mixed (Y : Scene k F M) (u v w : Row α) :=
  if Y.lost u w = Y.tip v then
    (if Y.drop w = Y.lost v u then CaseOne Y u v w else CaseTwo Y u v w)
  else CaseThree Y u v w

theorem TypeA.mixed (x : TypeA Y u v) (y : TypeB Y u w) : Mixed Y u v w := by
  have n : v ≠ w := fun f => x.tips ((congrArg Y.tip f).trans y.2)
  have g := Y.move x.1.left
  obtain ⟨X,L,R,i,j,b⟩ := x.roles.place y.roles g.lost.1 g.fresh.2
  obtain ⟨r,d⟩ := zoom_ok checkedAB i j
  have h := b.hub x.1.left
  have m := h.row_A x b.left.head b.left.next b.right.head
  have p := h.row_B y b.otherLeft.head b.otherRight.head b.otherRight.next
  have e := mt (m.equal p).mpr n
  have l := board_three Y.frame h.central
    (h.named_A x b.left.head b.left.next b.right.head)
    (h.named_B y b.otherLeft.head b.otherRight.head b.otherRight.next)
  let J := mainMask 2 L
  let T := abBoard J (L.getD 0 0) (R.getD 0 0) (R.getD 1 0)
  change Base k F M X T at l
  have eq : space X T.positions = {u,v,w} := space_exact (C := centre J)
    (E := cardA J 4 8 16)
    (G := cardB J (L.getD 0 0) (R.getD 0 0) (R.getD 1 0)) h.rep m p
  have see {a b : α} {i j : ℕ} (a' : Point X a i) (b' : Point X b j)
      (a0 : a ∈ u) (b0 : b ∉ u)
      (f : Known k F M X T.positions (J ^^^ i ^^^ j)) : Seen k F M u v w a b := by
    rw [Seen,←eq]
    exact named_change (T := T) h.rep a' b' a0 b0 f
  simp only [ab,Bool.or_eq_true,beq_iff_eq] at d
  have f := l.sound (d.resolve_left e)
  have h' : (L.getD 0 0 == 8) = true ↔ Y.lost u w = Y.tip v :=
    beq_iff_eq.trans (b.otherLeft.head.inj b.left.next)
  have z' : (R.getD 1 0 == 16) = true ↔ Y.drop w = Y.lost v u :=
    beq_iff_eq.trans (b.otherRight.next.inj b.right.head)
  have a0 := (Y.base_mem.mp x.in_base).1
  unfold Mixed
  split
  next v' =>
    rw [Finite.mixed,ite_eq_left (h'.mpr v')] at f
    split
    next t =>
      rw [ite_eq_left (z'.mpr t)] at f
      obtain ⟨_,m',k'⟩ := f
      rw [List.mem_singleton.mp m'] at k'
      exact ⟨see h.drop b.otherRight.next g.lost.1 y.drop_out (k' _ List.mem_cons_self),
        see b.left.head h.tip x.1.pivot.within g.fresh.2
          (k' _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    next t =>
      rw [ite_eq_right (mt z'.mp t)] at f
      obtain ⟨_,m',k'⟩ := f
      rw [mixedII] at m'
      rcases List.mem_cons.mp m' with rfl | m'
      · refine ⟨see b.left.next h.tip a0 g.fresh.2 (k' _ List.mem_cons_self),
          see b.left.head b.right.head x.1.pivot.within x.1.pivot.beyond
            (k' _ (List.mem_cons_of_mem _ List.mem_cons_self)),.inl ⟨?_,?_⟩⟩
        · exact see h.drop b.otherRight.head g.lost.1 y.1.pivot.beyond
            (k' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact see b.otherLeft.head b.otherRight.next y.1.pivot.within y.drop_out
          (k' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))
      rw [List.mem_singleton.mp m'] at k'
      refine ⟨see b.left.next h.tip a0 g.fresh.2 (k' _ List.mem_cons_self),
        see b.left.head b.right.head x.1.pivot.within x.1.pivot.beyond
          (k' _ (List.mem_cons_of_mem _ List.mem_cons_self)),.inr ⟨?_,?_⟩⟩
      · exact see h.drop b.otherRight.next g.lost.1 y.drop_out
          (k' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      exact see b.otherLeft.head b.otherRight.head y.1.pivot.within y.1.pivot.beyond
        (k' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
  next v' =>
    rw [Finite.mixed,ite_eq_right (mt h'.mp v')] at f
    split at f
    next t =>
      obtain ⟨a,c⟩ := Bool.and_eq_true _ _ |>.mp t
      refine ⟨mt (b.otherLeft.head.inj b.left.head).mpr (bne_iff_ne.mp a),z'.mp c,?_⟩
      obtain ⟨_,m',k'⟩ := f
      rw [mixedIII] at m'
      rcases List.mem_cons.mp m' with rfl | m'
      · exact .inl (see b.left.head b.right.head x.1.pivot.within x.1.pivot.beyond
          (k' _ List.mem_cons_self))
      rw [List.mem_singleton.mp m'] at k'
      exact .inr (see b.left.next b.right.head a0 x.1.pivot.beyond (k' _ List.mem_cons_self))
    exact False.elim (outcome_ne f rfl)

theorem TypeA.diff_mixed (x : TypeA Y u v) (y : TypeB Y u w) (d : Y.lost u w ≠ Y.tip v) :
    CaseThree Y u v w := by
  have g := x.mixed y
  rwa [Mixed,ite_eq_right d] at g

end PrivateCover.Full
