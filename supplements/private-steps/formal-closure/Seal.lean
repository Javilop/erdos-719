module

public import TicketRoles
import all PrivateDirections

/-! A complete numerical encoding of one special request, together with two forced pair gains. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Finite
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g : α} {i j l m n o : ℕ}

variable {X : Chart α}

variable {L Q P R S U V W : List α} {Y Z : List ℕ}

structure Seal where
  root : ℕ
  book : Bool
  inner : List ℕ
  outer : List ℕ

namespace Seal

def dir (D' : Seal) := D'.inner.getD 0 0
def middle (D' : Seal) := D'.inner.getD 1 0
def hole (D' : Seal) := D'.outer.getD 0 0
def cut (D' : Seal) := if D'.book then 1 else D'.inner.getD 2 0
def added (D' : Seal) := if D'.book then D'.outer.getD 1 0 else D'.dir
def pin (D' : Seal) := if D'.book then D'.outer.getD 2 0 else D'.outer.getD 1 0

def target (D' : Seal) := D'.root ^^^ D'.dir ^^^ D'.hole
def rich (D' : Seal) := D'.target ^^^ D'.middle ^^^ 2
def other (D' : Seal) := D'.target ^^^ D'.cut ^^^ D'.pin
def first (D' : Seal) := D'.rich ^^^ 1 ^^^ D'.dir
def aux (D' : Seal) := D'.rich ^^^ D'.cut ^^^ D'.added
def last (D' : Seal) := D'.other ^^^ D'.middle ^^^ D'.added

def cards (D' : Seal) : List Card := [⟨D'.rich,[D'.first,D'.aux]⟩,⟨D'.other,[D'.last]⟩]
def extras (D' : Seal) : List Extra :=
  [⟨D'.target,[D'.rich,D'.root,D'.other]⟩,
   ⟨D'.target ^^^ D'.hole ^^^ 2,[D'.rich,D'.root]⟩,
   ⟨D'.target ^^^ D'.middle ^^^ D'.pin,[D'.rich,D'.other]⟩]

def data (D' : Seal) : Board := ⟨D'.cards,D'.extras⟩

end Seal

variable [Nonempty α] {S' : Scene k F M} {T : Ticket S' t v} {D' : Seal}

structure Sealed (X : Chart α) (T : Ticket S' t v) (D' : Seal) : Prop where
  hub : Hub S' X v D'.root
  form : D'.book = T.book
  inner : Named X T.inners D'.inner
  outer : Named X T.outers D'.outer

namespace Sealed

theorem dir (h : Sealed X T D') : Point X (gone v t) D'.dir := by
  have g := h.inner
  rw [Ticket.inners] at g
  split at g <;> exact Named.head g

theorem middle (h : Sealed X T D') : Point X T.middle D'.middle := by
  have g := h.inner
  rw [Ticket.inners] at g
  split at g <;> exact Named.next g

theorem hole (h : Sealed X T D') : Point X (gone t v) D'.hole := by
  have g := h.outer
  rw [Ticket.outers] at g
  split at g <;> exact Named.head g

theorem cut (h : Sealed X T D') : Point X T.cut D'.cut := by
  have g := h.inner
  rw [Seal.cut,h.form]
  rw [Ticket.inners] at g
  split at g
  next b => rw [ite_eq_left b,T.book_cut b];exact h.hub.drop
  next b => rw [ite_eq_right b];exact Named.last g

theorem added (h : Sealed X T D') : Point X T.added D'.added := by
  have g := h.outer
  rw [Seal.added,h.form]
  rw [Ticket.outers] at g
  split at g
  next b => rw [ite_eq_left b];exact Named.next g
  next b =>
    rw [ite_eq_right b,T.top_add (Bool.eq_false_iff.mpr b)]
    exact h.dir

theorem pin (h : Sealed X T D') : Point X T.pin D'.pin := by
  have g := h.outer
  rw [Seal.pin,h.form]
  rw [Ticket.outers] at g
  split at g
  next b => rw [ite_eq_left b];exact Named.last g
  next b => rw [ite_eq_right b];exact Named.next g

theorem target (h : Sealed X T D') : Says X t D'.target :=
  h.hub.rep.step T.main h.dir h.hole

theorem rich (h : Sealed X T D') : Says X T.center D'.rich :=
  h.target.step T.centre_move h.middle h.hub.tip

theorem other (h : Sealed X T D') : Says X T.last D'.other :=
  h.target.step T.last_move h.cut h.pin

theorem first (h : Sealed X T D') : Says X T.first D'.first :=
  h.rich.step T.first_move h.hub.drop h.dir

theorem aux (h : Sealed X T D') : Says X T.aux D'.aux :=
  h.rich.step T.aux_move h.cut h.added

theorem last (h : Sealed X T D') : Says X (S'.P T.last) D'.last :=
  h.other.step T.last_private h.middle h.added

theorem valid (h : Sealed X T D') : Base k F M X D'.data := by
  refine ⟨S'.frame,?_,?_⟩
  · intro j hj
    change j ∈ D'.cards at hj
    simp only [Seal.cards,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact h.rich.double h.first h.aux T.info.A.left.1 T.info.A.first.1 T.info.B.first.1 T.complete
    exact h.other.single h.last T.info.B.right.1 (S'.good _ T.other_single)
  intro j hj
  change j ∈ D'.extras at hj
  simp only [Seal.extras,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact h.rich.scope3 h.hub.rep h.other h.target T.info.scope
  · exact h.rich.scope2 h.hub.rep
      (h.target.step (replace_move T.main.fresh.1 T.centre_move.fresh.2) h.hole h.hub.tip) T.extraE
  exact h.rich.scope2 h.other
    (h.target.step (replace_move T.centre_move.lost.1 T.last_move.fresh.2) h.middle h.pin) T.extraL

end Sealed

end PrivateCover.Full.Finite
