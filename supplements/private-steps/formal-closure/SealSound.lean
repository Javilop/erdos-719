module

public import SealCheck
import all PrivateDirections

/-! All diagram conclusions are read through the checked trees. Duplicate representatives are allowed only with identical lists. -/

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

variable [Nonempty α] {S' : Scene k F M} {T : Ticket S' t v} {B' : Ticket S' w v}

theorem widths (T : Ticket S' t v) :
    T.inners.length = innCount T.book ∧ T.outers.length = outCount T.book := by
  cases b : T.book <;> simp [Ticket.inners,Ticket.outers,b,innCount,outCount]

theorem primary (p : Placed X v (S'.drop v) (S'.tip v) T.inners T.outers U V Y Z) :
    Sealed X T (firstSeal T.book Y) := by
  obtain ⟨i,j⟩ := widths T
  have a := p.hub T.single
  have b := p.left
  have c := p.right
  rw [i] at a b c
  rw [j] at c
  exact ⟨a,rfl,b,c⟩

theorem secondary (p : Placed X v (S'.drop v) (S'.tip v) T.inners T.outers
    B'.inners B'.outers Y Z) : Sealed X B' (nextSeal T.book B'.book Y Z) := by
  have a := p.hub T.single
  rw [(widths T).1] at a
  exact ⟨a,rfl,p.otherLeft,p.otherRight⟩

omit [Nonempty α] in
theorem test_seals (b c : Bool) : ∃ t, sealTest b c t = true := by
  cases b <;> cases c
  · exact ⟨_,checkedTopTop⟩
  · exact ⟨_,checkedTopBook⟩
  · exact ⟨_,checkedBookTop⟩
  exact ⟨_,checkedBookBook⟩

omit [Nonempty α] in
theorem test_nearA (b : Bool) : ∃ t, testA b t = true := by
  cases b
  · exact ⟨_,checkedTopA⟩
  exact ⟨_,checkedBookA⟩

omit [Nonempty α] in
theorem test_nearB (b : Bool) : ∃ t, testB b t = true := by
  cases b
  · exact ⟨_,checkedTopB⟩
  exact ⟨_,checkedBookB⟩

theorem two_seals {s r : Seal} (x : Sealed X T s) (y : Sealed X B' r) :
    Base k F M X (doubled s r) := by
  refine ⟨S'.frame,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | l
    · exact x.hub.central
    exact (List.mem_append.mp l).elim (x.valid.rows j) (y.valid.rows j)
  intro j hj
  exact (List.mem_append.mp hj).elim (x.valid.extra j) (y.valid.extra j)

theorem one_seal {s : Seal} {c : Card} (x : Sealed X T s) (y : Correct k F M X c) :
    Base k F M X (neighbour s c) := by
  refine ⟨S'.frame,?_,x.valid.extra⟩
  intro j hj
  rcases List.mem_append.mp hj with l | l
  · rcases List.mem_cons.mp l with rfl | t
    · exact x.hub.central
    rw [List.mem_singleton.mp t]
    exact y
  exact x.valid.rows j l

end PrivateCover.Full.Finite
