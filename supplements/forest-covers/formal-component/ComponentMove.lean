module

public import PositionObstruction

/-! A switch keeps the representative at each position fixed. When pairs are present, test only unblocked rows containing one of these representatives. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

def Clear (P : Parts α) (t : Row α) :=
  ∀ g ∈ P, ∀ x ∈ g.2, Avoid t (side g x)

def Shield (F : Family α) (S P : Parts α) :=
  ∀ i ∈ S, ∀ t ∈ F, i.1 ⊆ t → ¬Blocked P t → Clear P t

def revise (i : Part α) (t : Row α) : Part α := (i.1,t \ i.1)

theorem revise_owner (a : i.1 ⊆ t) : owner (revise i t) = t := union_sdiff_of_subset a

theorem revise_single (o : Product F S P) (m : i ∈ S) (l : t ∈ F) (a : i.1 ⊆ t) :
    Single F (revise i t) := by
  have b := o.single _ m
  refine ⟨b.left,?_,?_,by rw [revise_owner a];exact l⟩
  · change #(t \ i.1) = 2
    rw [card_sdiff_of_subset a,o.size _ l,b.left]
  exact disjoint_left.mpr fun _ h q => (mem_sdiff.mp q).2 h

theorem restrict_singles (o : Product F S P) (a : I ⊆ S) : Product F I P :=
  ⟨o.size,fun _ m => o.single _ (a m),o.pair,fun _ m _ l => o.ss _ (a m) _ (a l),
    fun _ m => o.sp _ (a m),o.pp,fun _ m _ l => o.reps _ (a m) _ (a l)⟩

theorem insert_single (o : Product F S P) (s : Single F i) (h : Clear P (owner i))
    (d : ∀ j ∈ S, Avoid (owner i) (owner j)) (a : ∀ j ∈ S, Disjoint i.1 j.1) :
    Product F (insert i S) P := by
  refine ⟨o.size,?_,o.pair,?_,?_,o.pp,?_⟩
  · intro j m
    rcases mem_insert.mp m with rfl | l
    · exact s
    exact o.single _ l
  · intro j m k l n
    rcases mem_insert.mp m with rfl | b <;> rcases mem_insert.mp l with rfl | c
    · exact False.elim (n rfl)
    · exact d _ c
    · exact (d _ b).flip
    exact o.ss _ b _ c n
  · intro j m
    rcases mem_insert.mp m with rfl | l
    · exact h
    exact o.sp _ l
  intro j m k l n
  rcases mem_insert.mp m with rfl | b <;> rcases mem_insert.mp l with rfl | c
  · exact False.elim (n rfl)
  · exact a _ c
  · exact (a _ b).symm
  exact o.reps _ b _ c n

theorem Shield.clean (h : Shield F S P) (o : Product F S P) (p : Pending F S P t)
    (m : i ∈ contacts S t) : Clear P t :=
  h i (mem_contacts.mp m).1 t p.1 (p.rep o m) p.2.2

theorem both_split (o : Product F S P) (m : t ∈ both F S P) (a : i ∈ contacts S t) :
    ∃ j ∈ S, j ≠ i ∧ contacts S t = {i,j} ∧ Reciprocal i j ∧ t = i.1 ∪ j.1 := by
  obtain ⟨p,h⟩ := mem_both.mp m
  obtain ⟨j,l,n⟩ := exists_mem_ne (by rw [h];decide : 1 < #(contacts S t)) i
  exact ⟨_,(mem_contacts.mp l).1,n,p.exactly o a l n.symm⟩

theorem sole_member (m : t ∈ lone F S P i) : i ∈ contacts S t := by
  rw [(mem_lone.mp m).2]
  simp

theorem reciprocal_flip (h : Reciprocal i j) : Reciprocal j i := ⟨h.1.symm,h.2.2,h.2.1⟩

end Representatives.Positions
