module

public import Roles
import all PrivateDirections

/-! The graph on single positions with one fixed naming of their unique private rows. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

structure Scene (k : ℕ) (F M : Finset (Row α)) where
  frame : Frame k F M
  P : Row α → Row α
  good : ∀ u ∈ singles k F M, Single k F M u (P u)

def Frame.scene (h : Frame k F M) : Scene k F M where
  frame := h
  P := fun u => if x : Sits k F M u then x.choose else ∅
  good := by
    intro u a
    have e := (mem_singles.mp a).2
    rw [dite_eq_left e]
    exact e.choose_spec

structure Adj (Y : Scene k F M) (u v : Row α) : Prop where
  left : u ∈ singles k F M
  right : v ∈ singles k F M
  ne : u ≠ v
  common : #(u ∩ v) + 2 = k
  touch : Touch k (Y.P u) (Y.P v)

variable {Y : Scene k F M}

theorem Adj.swap (l : Adj Y u v) : Adj Y v u :=
  ⟨l.right,l.left,l.ne.symm,by rw [inter_comm,l.common],rev l.touch⟩

theorem Adj.u_mem (l : Adj Y u v) : u ∈ M := (mem_singles.mp l.left).1

theorem Adj.v_mem (l : Adj Y u v) : v ∈ M := (mem_singles.mp l.right).1

theorem Adj.p (l : Adj Y u v) : Private k F M u (Y.P u) := (Y.good _ l.left).1

theorem Adj.q (l : Adj Y u v) : Private k F M v (Y.P v) := (Y.good _ l.right).1

theorem Adj.link (l : Adj Y u v) : Link k F M u v := ⟨_,_,l.p,l.q,l.touch⟩

theorem Adj.trial (l : Adj Y u v) (r : Adj Y u w) (n : v ≠ w) : Trial k F M u v w :=
  Y.frame.trial l.u_mem l.v_mem r.v_mem l.ne r.ne n l.link r.link
    (.inl (mem_singles.mp l.left).2)

theorem Adj.count (l : Adj Y u v) : #(u \ v) = 2 := by
  have g := card_sdiff_add_card_inter u v
  have h := l.common
  have s := Y.frame.rep_size l.u_mem
  omega

theorem Adj.options_ne (l : Adj Y u v) : Y.P u ≠ Y.P v :=
  fun e => l.ne (private_neighbour (show Private k F M u (Y.P v) from e ▸ l.p) l.v_mem l.q)

variable [Nonempty α]

def Scene.drop (Y : Scene k F M) (u : Row α) := gone u (Y.P u)
def Scene.tip (Y : Scene k F M) (u : Row α) := gone (Y.P u) u
def Scene.base (Y : Scene k F M) (u : Row α) := u.erase (Y.drop u)
def Scene.lost (Y : Scene k F M) (u v : Row α) := gone (Y.P u) (Y.P v)

theorem Scene.move (Y : Scene k F M) (a : u ∈ singles k F M) :
    Move u (Y.P u) (Y.drop u) (Y.tip u) :=
  Y.frame.movePrivate (mem_singles.mp a).1 (Y.good _ a).1

theorem Scene.base_mem (Y : Scene k F M) :
    a ∈ Y.base u ↔ a ∈ u ∧ a ≠ Y.drop u := by
  simp only [Scene.base,mem_erase,and_comm]

theorem Scene.base_size (Y : Scene k F M) (a : u ∈ singles k F M) :
    #(Y.base u) = k - 1 := by
  have g := card_erase_add_one (Y.move a).lost.1
  have s := Y.frame.rep_size (mem_singles.mp a).1
  unfold Scene.base
  omega

theorem Adj.move (l : Adj Y u v) :
    Move (Y.P u) (Y.P v) (Y.lost u v) (Y.lost v u) :=
  move_touch (Y.frame.private_size l.p) (Y.frame.private_size l.q) l.options_ne l.touch

theorem Adj.pivot (l : Adj Y u v) :
    Pivot u (Y.P u) (Y.P v) (Y.drop u) (Y.tip u) (Y.lost u v) (Y.lost v u) :=
  (Y.move l.left).pivot (Y.frame.private_size l.q) l.move (l.q.2.2.2 _ l.u_mem l.ne)

theorem Adj.in_base (l : Adj Y u v) : Y.lost u v ∈ Y.base u :=
  Y.base_mem.mpr ⟨l.pivot.within,l.pivot.ad.symm⟩

theorem Adj.tip_in (l : Adj Y u v) : Y.tip v ∈ Y.P u := l.swap.pivot.bin

theorem Adj.drop_out (l : Adj Y u v) : Y.drop v ∉ Y.P u := l.swap.pivot.aout

theorem Adj.diff (l : Adj Y u v) : Y.tip v ≠ Y.lost u v := fun e =>
  l.move.lost.2 (e ▸ (Y.move l.right).fresh.1)

theorem Adj.two_shapes (l : Adj Y u v) :
    (Y.tip v = Y.tip u ∧ Y.drop v ≠ Y.drop u) ∨
    (Y.drop v = Y.drop u ∧ Y.tip v ≠ Y.tip u) := by
  have x := Y.move l.left
  have y := Y.move l.right
  have g := l.move
  have a : Y.lost u v ∉ v := by
    intro f
    have e : Y.lost u v ≠ Y.drop v := fun s => l.drop_out (s ▸ g.lost.1)
    exact g.lost.2 (y.keep f e)
  by_cases e : Y.tip v = Y.tip u
  · left
    refine ⟨e,fun f => ?_⟩
    apply disjoint_tests _ (Y.frame.pk _ l.u_mem _ l.v_mem l.ne)
    apply touch_except (Y.frame.rep_size l.u_mem) (Y.lost u v)
    intro i hi iz
    by_cases q : i = Y.drop u
    · exact q.symm ▸ (f ▸ y.lost.1)
    exact y.reverse.keep (g.keep (x.keep hi q) iz) (fun z => x.fresh.2 (z.trans e ▸ hi))
  right
  refine ⟨?_,e⟩
  by_contra ng
  have b : Y.drop u ∉ v := fun s => x.lost.2
    (g.reverse.keep (y.keep s (Ne.symm ng)) (fun v => l.pivot.beyond (v ▸ x.lost.1)))
  have i := x.reverse.keep l.tip_in e
  have d : Y.tip v ≠ Y.drop u := fun j => x.lost.2 (j ▸ l.tip_in)
  have f : ({Y.drop u,Y.lost u v,Y.tip v} : Row α) ⊆ u \ v := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact mem_sdiff.mpr ⟨x.lost.1,b⟩
    · exact mem_sdiff.mpr ⟨l.pivot.within,a⟩
    exact mem_sdiff.mpr ⟨i,y.fresh.2⟩
  have o := card_le_card f
  simp [l.count,l.pivot.ad,d.symm,l.diff.symm] at o

end PrivateCover.Full
