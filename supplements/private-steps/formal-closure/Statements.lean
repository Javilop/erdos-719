module

public import PrivateSteps
import all PrivateDirections

/-!
A standalone statement of both assertions. The definitions and theorem statements
use finite sets and cardinalities only. The proof terms link these formulations to
the internal development, including the precise private moves and local tests.
-/

@[expose] public section
noncomputable section
namespace PrivateCover.Submission
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]

def replacement (k : ℕ) (F M : Finset (Finset α)) (u p : Finset α) :=
  p ∈ F ∧ p ∉ M ∧ k ≤ #(u ∩ p) + 1 ∧ ∀ v ∈ M, v ≠ u → #(p ∩ v) + 2 ≤ k

def nonemptyLists (k : ℕ) (F M : Finset (Finset α)) :=
  ∀ u ∈ M, ∃ p, replacement k F M u p

def passes (k : ℕ) (F M : Finset (Finset α)) :=
  nonemptyLists k F M ∧ ∀ u ∈ M, ∀ p, replacement k F M u p →
    nonemptyLists k F (insert p (M.erase u)) ∧ ∀ v ∈ insert p (M.erase u), ∀ q,
    replacement k F (insert p (M.erase u)) v q →
    nonemptyLists k F (insert q ((insert p (M.erase u)).erase v))

def adjacent (k : ℕ) (F M : Finset (Finset α)) (u v : Finset α) :=
  ∃ p q, replacement k F M u p ∧ replacement k F M v q ∧ k ≤ #(p ∩ q) + 1

def single (k : ℕ) (F M : Finset (Finset α)) (u : Finset α) :=
  ∃ p, replacement k F M u p ∧ ∀ q, replacement k F M u q → q = p

def induced (k : ℕ) (F M I : Finset (Finset α)) :=
  F.filter fun t => ∀ z ∈ M \ I, #(t ∩ z) + 2 ≤ k

def triples (k : ℕ) (F M D : Finset (Finset α)) :=
  ∀ u ∈ M \ D, ∀ v ∈ M \ D, ∀ w ∈ M \ D, u ≠ v → u ≠ w → v ≠ w →
    adjacent k F M u v → adjacent k F M u w →
    (single k F M u ∨ single k F M v ∨ single k F M w) →
    passes k (induced k F M {u,v,w}) {u,v,w}

def packing (k : ℕ) (R : Finset (Finset α)) :=
  ∀ u ∈ R, ∀ v ∈ R, u ≠ v → #(u ∩ v) + 2 ≤ k

variable {k : ℕ} {F M D : Finset (Finset α)}

theorem induced_eq (I : Finset (Finset α)) : induced k F M I = remaining k F (M \ I) := by
  ext t
  rw [induced,mem_filter,mem_remaining]
  rfl

theorem tests_eq : triples k F M D ↔ Full.Local k F M D := by
  simp only [triples,induced_eq]
  rfl

/-- Theorem 1 for k = 3 and k ≥ 5. -/
theorem global_bound (rank : k = 3 ∨ 5 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (maximum : ∀ R ⊆ F, packing k R → #R ≤ #M) (test : passes k F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a + 1 = k) ∧ #C ≤ (k - 1) * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  Full.global_private_steps rank size sub pk maximum test

/-- Theorem 2 for k = 3 and k ≥ 5. The graph and singles use the original lists. -/
theorem local_bound (rank : k = 3 ∨ 5 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (maximum : ∀ R ⊆ F, packing k R → #R ≤ #M) (ds : D ⊆ M)
    (positive : ∀ u ∈ M \ D, ∃ p, replacement k F M u p) (test : triples k F M D) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a + 1 = k) ∧ #C ≤ (k - 1) * #M + #D ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  Full.local_private_steps rank size sub pk maximum ds positive (tests_eq.mp test)

end PrivateCover.Submission
