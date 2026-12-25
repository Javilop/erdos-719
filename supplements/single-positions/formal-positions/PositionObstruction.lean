module

public import PositionInsertion

/-! An explicit sufficient condition from the insertion argument. Distinct local positions need only be tested on a common run, and remote witnesses need a local endpoint. -/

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

def Unrelated (F : Family α) (S P : Parts α) :=
  ∀ B ⊆ both F S P, Linked S P B →
    ∀ i ∈ vertices S B, ∀ t ∈ lone F S P i,
      (∀ j ∈ vertices S B, i ≠ j → ∀ u ∈ lone F S P j, ¬Compatible P t u) ∧
      ¬Remote S P B i t

theorem unrelated_bound (o : Product F S P) (p : Paths Reciprocal S)
    (n : #S + #P = packingNumber F) (h : Unrelated F S P) :
    coverNumber F ≤ 3 * packingNumber F := by
  apply no_bad_bound o n
  intro B b
  obtain ⟨i,m,j,l,v,t,u,r,s,a⟩ := b.collision o p n
  obtain ⟨_,d,_⟩ := b
  have x := h _ d.rows d.linked _ m _ r.1
  have y := h _ d.rows d.linked _ l _ s.1
  exact (a.resolve_left (x.1 _ l v _ s.1)).elim x.2 y.2

theorem separation_bound (o : Product F S P) (p : Paths Reciprocal S)
    (n : #S + #P = packingNumber F)
    (a : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t ∈ lone F S P i, ∀ u ∈ lone F S P j, Avoid t u)
    (b : ∀ t u, Pending F S P t → Pending F S P u →
      Disjoint (contacts S t) (contacts S u) → ¬Opposite P t u) :
    coverNumber F ≤ 3 * packingNumber F := by
  apply unrelated_bound o p n
  intro B d _ i m t l
  obtain ⟨v,e⟩ := mem_lone.mp l
  constructor
  · intro j k f u r
    have h := a _ (vertices_sub _ _ m) _ (vertices_sub _ _ k) f _ l _ r
    obtain ⟨q,y⟩ := mem_lone.mp r
    exact fun w => b t u v q (by rw [e,y];simpa using f) (w.resolve_left (not_touch.mpr h))
  rintro ⟨u,k,f,w⟩
  exact b t u v (mem_both.mp (d k)).1 (by rw [e];simpa using f) w

theorem private_packing (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (n : #A = packingNumber F) (d : ∀ B ⊆ A, 2 * #B ≤ #(ground B))
    (h : ∀ t ∈ A, ∀ u ∈ A, Private F A t → Private F A u → t = u) :
    coverNumber F ≤ 3 * packingNumber F := by
  have p : Input F A ∅ := ⟨o,m,by simp,l,by simp,by simp⟩
  exact private_bound p (by rw [card_empty,Nat.add_zero,n]) d h

end Representatives.Positions
