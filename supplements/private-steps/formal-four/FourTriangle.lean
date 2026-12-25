module

public import FourBranch
import all PrivateDirections

/-! The two forced rows for an A triangle. The proof tree is checked against the same sound board semantics as the general tables. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Four
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 4 F M} {P : Row α → Row α}


open _root_.PrivateCover.Full.Finite

def triangle (y z : List ℕ) (r : Tree) :=
  let u := mainMask 2 y
  let h := y.getD 0 0
  let f := y.getD 1 0
  let c := z.getD 0 0
  (cardA u 4 8 16).id == (cardA u h f c).id || h != 4 || f == 8 ||
    verify (aaBoard u h f c) [[u ^^^ 4 ^^^ 16,u ^^^ 8 ^^^ 2]] r

def triangleTrees : List Tree := [
  .rows,
  .rows,
  .rows,
  .rows,
  .rows,
  .rows,
  (.split ⟨0,78,2,139,1,false⟩ [(85,(.split ⟨0,78,1,83,2,false⟩ [(201,(.split ⟨0,78,2,201,1,true⟩ [(15,(.pack [90,85,15,201]))])),(141,(.split ⟨1,90,0,77,2,false⟩ [(147,(.pack [90,141,85,147])),(195,(.pack [90,141,195,85]))]))])),(89,(.split ⟨0,78,1,89,2,true⟩ [(71,.rows)]))]),
  .rows,
  .rows,
  .rows,
  .rows,
  .rows,
  .rows,
  .rows]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem triangleChecked : batch triangle (zoom 2 1 2 1) triangleTrees = true := by
  decide +kernel

theorem two_rows (x : TypeA Y u v) (y : TypeA Y u w) (n : v ≠ w)
    (a : Y.lost u w = Y.lost u v) :
    Seen 4 F M u v w (Y.lost u v) (Y.lost v u) ∧ Seen 4 F M u v w (Y.tip v) (Y.tip u) := by
  have g := Y.move x.1.left
  obtain ⟨X,L,R,i,j,b⟩ := x.roles.place y.roles g.lost.1 g.fresh.2
  obtain ⟨r,d⟩ := zoom_ok triangleChecked i j
  have h := b.hub x.1.left
  have m := h.row_A x b.left.head b.left.next b.right.head
  have p := h.row_A y b.otherLeft.head b.otherLeft.next b.otherRight.head
  have e := mt (m.equal p).mpr n
  have l := board_three Y.frame h.central
    (h.named_A x b.left.head b.left.next b.right.head)
    (h.named_A y b.otherLeft.head b.otherLeft.next b.otherRight.head)
  let J := mainMask 2 L
  let T := aaBoard J (L.getD 0 0) (L.getD 1 0) (R.getD 0 0)
  change Base 4 F M X T at l
  have eq : space X T.positions = {u,v,w} := space_exact (C := centre J)
    (E := cardA J 4 8 16)
    (G := cardA J (L.getD 0 0) (L.getD 1 0) (R.getD 0 0)) h.rep m p
  have f := (b.otherLeft.head.inj b.left.head).mpr a
  have z := mt (b.otherLeft.next.inj b.left.next).mp (x.separate y n).1.symm
  simp only [triangle,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at d
  obtain ⟨_,m',k'⟩ := l.sound (d.resolve_left (by tauto))
  rw [List.mem_singleton.mp m'] at k'
  rw [Seen,Seen,←eq]
  exact ⟨named_change (T := T) h.rep b.left.head b.right.head x.1.pivot.within
    x.1.pivot.beyond (k' _ List.mem_cons_self),
    named_change (T := T) h.rep b.left.next h.tip (Y.base_mem.mp x.in_base).1
      g.fresh.2 (k' _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

end PrivateCover.Full.Four
