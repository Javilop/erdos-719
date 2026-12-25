module

public import Ticket
import all PrivateDirections

/-! Distinctness of the special roles, inside and outside the designated representative. -/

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

variable {t' : Row α}

namespace Ticket
variable (r' : Ticket Y t v)

def inners (r' : Ticket Y t v) :=
  if r'.book then [gone v t,r'.middle] else [gone v t,r'.middle,r'.cut]

def outers (r' : Ticket Y t v) :=
  if r'.book then [gone t v,r'.added,r'.pin] else [gone t v,r'.pin]

theorem book_cut (b : r'.book = true) : r'.cut = Y.drop v := by
  have g := r'.form
  rwa [ite_eq_left b] at g

theorem top_add (b : r'.book = false) : r'.added = gone v t := by
  have g := r'.form
  rwa [ite_eq_right (by simp [b])] at g

theorem different_add (b : r'.book = true) : r'.added ≠ gone v t := by
  intro e
  have g := r'.aux_move
  rw [r'.book_cut b,e] at g
  exact r'.info.distinct (r'.first_move.same g)

theorem different_cut (b : r'.book = false) : r'.cut ≠ Y.drop v := by
  intro e
  have g := r'.aux_move
  rw [r'.top_add b,e] at g
  exact r'.info.distinct (r'.first_move.same g)

theorem hole_cross : r'.middle ≠ gone t v := fun e => r'.info.A.ne
  (Y.frame.holes r'.target r'.info.A.left r'.info.A.right e)

theorem cut_cross : r'.cut ≠ gone t v := fun e => r'.owners_ne
  (Y.frame.holes r'.target r'.info.B.right r'.info.A.right e).symm

theorem pin_cross : r'.pin ≠ gone v t := fun e => r'.owners_ne
  (Y.frame.pins r'.target r'.info.B.right r'.info.A.right e).symm

theorem common_pin : r'.pin ≠ Y.tip v := fun e => r'.info.B.ne
  (Y.frame.pins r'.target r'.info.B.right r'.info.A.left
    (e.trans r'.centre_move.reverse.gone_eq.symm)).symm

theorem inner_diff : r'.middle ≠ r'.cut := fun e => r'.info.B.ne
  (Y.frame.holes r'.target r'.info.B.left r'.info.B.right e)

theorem outer_diff : r'.added ≠ r'.pin := fun e =>
  r'.last_private.fresh.2 (e.symm ▸ r'.last_move.fresh.1)

theorem adds_out : r'.added ∉ t := by
  have m := Y.frame.pivot r'.target r'.info.B.left r'.info.B.first
  exact r'.aux_move.reverse.gone_eq ▸ m.beyond

include r' in
theorem direction_base : gone v t ∈ Y.base v :=
  Y.base_mem.mpr ⟨r'.main.lost.1,fun e => r'.first_move.fresh.2
    (e.symm ▸ r'.first_move.lost.1)⟩

theorem middle_base : r'.middle ∈ Y.base v := by
  have g := r'.centre_move.lost
  exact Y.base_mem.mpr ⟨r'.main.reverse.keep g.1 r'.hole_cross,
    fun j => g.2 (j.symm ▸ r'.first_move.lost.1)⟩

theorem cut_base (b : r'.book = false) : r'.cut ∈ Y.base v :=
  Y.base_mem.mpr ⟨r'.main.reverse.keep r'.last_move.lost.1 r'.cut_cross,r'.different_cut b⟩

include r' in
theorem outer_ok : gone t v ∉ v ∧ gone t v ≠ Y.tip v :=
  ⟨r'.main.fresh.2,fun j => r'.centre_move.fresh.2 (j ▸ r'.main.fresh.1)⟩

theorem pin_ok : r'.pin ∉ v ∧ r'.pin ≠ Y.tip v :=
  ⟨fun a => r'.last_move.fresh.2 (r'.main.keep a r'.pin_cross),r'.common_pin⟩

theorem add_ok (b : r'.book = true) : r'.added ∉ v ∧ r'.added ≠ Y.tip v :=
  ⟨fun a => r'.adds_out (r'.main.keep a (r'.different_add b)),fun e =>
    r'.aux_move.fresh.2 (e.symm ▸ r'.centre_move.fresh.1)⟩

theorem roles : Roles v (Y.drop v) (Y.tip v) r'.inners r'.outers := by
  have i : gone v t ≠ r'.middle := fun j => r'.main.lost.2 (j.symm ▸ r'.centre_move.lost.1)
  have l : gone v t ≠ r'.cut := fun j => r'.main.lost.2 (j.symm ▸ r'.last_move.lost.1)
  have m : gone t v ≠ r'.pin := fun j => r'.last_move.fresh.2 (j ▸ r'.main.fresh.1)
  have n : gone t v ≠ r'.added := fun j => r'.adds_out (j ▸ r'.main.fresh.1)
  cases e : r'.book
  · rw [inners,outers,ite_eq_right (by simp [e]),ite_eq_right (by simp [e])]
    refine ⟨by simp [i,l,r'.inner_diff],by simp [m],?_,?_⟩
    · intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact Y.base_mem.mp r'.direction_base
      · exact Y.base_mem.mp r'.middle_base
      exact Y.base_mem.mp (r'.cut_base e)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact r'.outer_ok
    exact r'.pin_ok
  rw [inners,outers,ite_eq_left e,ite_eq_left e]
  refine ⟨by simp [i],by simp [n,m,r'.outer_diff],?_,?_⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Y.base_mem.mp r'.direction_base
    exact Y.base_mem.mp r'.middle_base
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact r'.outer_ok
  · exact r'.add_ok e
  exact r'.pin_ok

end Ticket

end PrivateCover.Full
