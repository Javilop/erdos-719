module

public import FourTriangle
import all PrivateDirections

/-! The second A arm would force one specific hole. Its second forced row already lies in the two-position restriction. -/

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

variable {E : Duo Y t P}


theorem Oblique.base (s : Oblique E w) :
    Y.base E.left = {Y.tip w,Y.lost E.left w,E.bL} := by
  symm
  apply eq_of_subset_of_card_le
  · intro j f
    simp only [mem_insert,mem_singleton] at f
    rcases f with rfl | rfl | rfl
    · exact s.arm.in_base
    · exact s.arm.1.in_base
    rw [←E.lostL]
    exact E.adj.1.in_base
  rw [Y.base_size s.arm.1.left,three_size s.arm.1.diff s.diff.symm s.names.1.symm]

theorem Oblique.second (s : Oblique E w) (x : TypeA Y E.left v) (n : w ≠ v) :
    Y.lost E.left v = Y.lost E.left w ∧ Y.tip v = E.bL := by
  have a := x.in_base
  have b := x.1.in_base
  simp only [s.base,mem_insert,mem_singleton] at a b
  have c := s.arm.separate x n
  have d := x.1.diff
  grind only

theorem Oblique.hole (s : Oblique E w) (x : TypeA Y E.left v) (n : w ≠ v)
    (i : u ∈ lonely Y t P) : gone t u = Y.tip w := by
  have a := E.other_hole i
  simp only [Duo.holes,mem_insert,mem_singleton,not_or] at a
  have o := lonely_own i
  have g := Y.frame.moveTarget E.pending.target o
  have j : gone t u ∈ Y.base E.left :=
    Y.base_mem.mpr ⟨E.one.keep g.lost.1 a.1,by rw [E.dropL];exact a.2⟩
  rw [s.base,mem_insert,mem_insert,mem_singleton] at j
  refine j.resolve_right ?_
  have h := (two_rows s.arm x n (s.second x n).1).1
  rw [←s.names.2.1] at h
  have l : ∀ r ∈ ({E.left,w,v} : Finset (Row α)), Own 4 M t r → r ∈ E.edge := by
    intro r hr b
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact False.elim (no_A_owner s.arm b)
    exact False.elim (no_A_owner x b)
  rintro (e|e)
  · exact no_hole s.arm.1.in_base s.names.1 h l o e
  exact E.one.fresh.2 (e ▸ g.lost.1)

def cut (E : Duo Y t P) (w : Row α) := replaceRow E.left (Y.tip w) E.tip

theorem Oblique.cut_move (s : Oblique E w) : Move E.left (cut E w) (Y.tip w) E.tip :=
  replace_move (Y.base_mem.mp s.arm.in_base).1 E.privL.fresh.2

theorem omitted (x : TypeA Y u v) : Y.tip v ∉ v ∧ Y.lost u v ∉ v := by
  refine ⟨(Y.move x.1.right).fresh.2,fun e => x.1.move.lost.2 ((Y.move x.1.right).keep e ?_)⟩
  rw [x.2]
  exact x.1.pivot.ad.symm

theorem Oblique.cut_scope (s : Oblique E w) (x : TypeA Y E.left v) (n : w ≠ v) :
    Scope 4 F M {E.left,w} (cut E w) := by
  obtain ⟨i,j⟩ := s.second x n
  have l : Scope 4 F M {E.left,w,v} (cut E w) := (two_rows s.arm x n i).2
  obtain ⟨a,b⟩ := omitted x
  rw [j] at a
  rw [i] at b
  exact l.without (avoid_of_two (Y.frame.size _ l.1)
    (s.cut_move.keep E.one.fresh.1 s.diff)
    (s.cut_move.keep s.arm.1.pivot.within s.arm.1.diff.symm) a b s.names.1)

theorem Oblique.pin (s : Oblique E w) : E.bL ∈ Y.P w :=
  s.arm.1.move.keep (s.arm.1.pivot.stem.keep E.one.fresh.1
    (by rw [E.dropL]; exact fun e => E.one.fresh.2 (e.symm ▸ E.two.lost.1))) s.names.1

theorem Oblique.other_tip (s : Oblique E w) (i : u ∈ lonely Y t P) : gone u t ≠ E.tip := by
  intro e
  have g := Y.frame.moveTarget E.pending.target (lonely_own i)
  have f := E.other_hole i
  simp only [Duo.holes,mem_insert,mem_singleton,not_or] at f
  have eq := equal_of_three (c := E.tip) Y.frame (lonely_own i).1 s.arm.1.v_mem E.a_ne
    (fun z => E.tip_out (z ▸ E.one.lost.1)) (fun z => E.tip_out (z ▸ E.two.lost.1))
    (g.keep E.one.lost.1 (Ne.symm f.1)) (g.keep E.two.lost.1 (Ne.symm f.2))
    (show E.tip ∈ u from e ▸ g.fresh.1) s.marks.1 s.marks.2.1 s.marks.2.2
  exact no_A_owner s.arm (eq ▸ lonely_own i)

end PrivateCover.Full.Four
