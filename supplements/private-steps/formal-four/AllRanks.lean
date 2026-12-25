module

public import FourBuy
public import Statements
import all PrivateDirections

/-! The private-step and local-triple bounds in every rank of the paper, with no nonemptiness assumptions. -/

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


theorem Frame.cover_all (h : Frame k F M) : Covered k F M := by
  by_cases e : k = 4
  swap
  · exact h.x6_cover (by have := h.rank; omega)
  subst k
  by_cases n : F.Nonempty
  · obtain ⟨r,j⟩ := n
    obtain ⟨a,_⟩ := card_pos.mp (by rw [h.size r j]; decide : 0 < #r)
    let : Nonempty α := ⟨a⟩
    exact Four.cover h.scene
  exact ⟨∅,by simp [Faces],by simp,fun _ e => False.elim (n ⟨_,e⟩)⟩

end PrivateCover.Full

namespace PrivateCover.Submission
open Finset Full
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ} {F M D : Finset (Finset α)}

/-- Theorem 1 of Two private steps, including rank four. -/
theorem global_all (rank : 3 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (maximum : ∀ R ⊆ F, packing k R → #R ≤ #M) (test : passes k F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a + 1 = k) ∧ #C ≤ (k - 1) * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t := by
  rw [Nat.mul_comm]
  exact Frame.cover_all ⟨rank,size,sub,pk,maximum,test.1,testing size sub pk test⟩

/-- Theorem 2 of Two private steps, including rank four. -/
theorem local_all (rank : 3 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (maximum : ∀ R ⊆ F, packing k R → #R ≤ #M) (ds : D ⊆ M)
    (positive : ∀ u ∈ M \ D, ∃ p, replacement k F M u p) (test : triples k F M D) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a + 1 = k) ∧ #C ≤ (k - 1) * #M + #D ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  thaw rank size sub ds
    (after_freeze rank size sub pk maximum ds positive (tests_eq.mp test)).cover_all

/-- A cover of four-sets by triples under the two-private-step hypothesis. -/
theorem four_steps (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (maximum : ∀ R ⊆ F, packing 4 R → #R ≤ #M) (test : passes 4 F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ #C ≤ 3 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t := by
  obtain ⟨C,h,b,g⟩ := global_all (by decide : 3 ≤ 4) size sub pk maximum test
  exact ⟨C,fun a i => by have := h a i;omega,b,g⟩

end PrivateCover.Submission
