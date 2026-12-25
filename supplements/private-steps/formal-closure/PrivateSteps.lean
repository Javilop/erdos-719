module

public import Freeze
public import ThreeCover
import all PrivateDirections

/-! Theorems 1 and 2, exactly in the ranks submitted under x6azcr. Neither the ground type nor the family is assumed nonempty. -/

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


theorem Frame.x6_cover (h : Frame k F M) (rank : k = 3 ∨ 5 ≤ k) :
    Covered k F M := by
  by_cases n : F.Nonempty
  · obtain ⟨r,j⟩ := n
    have r' := h.rank
    obtain ⟨a,_⟩ := card_pos.mp (by rw [h.size r j];omega : 0 < #r)
    let : Nonempty α := ⟨a⟩
    rcases rank with rfl | q
    · exact Three.cover h.scene
    exact h.high_cover q
  exact ⟨∅,by simp [Faces],by simp,fun _ e => False.elim (n ⟨_,e⟩)⟩

/-- Theorem 2. Only connected triples containing a single and disjoint from D are tested. -/
theorem local_private_steps (rank : k = 3 ∨ 5 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : Packing k M)
    (mx : Maximum k F M) (ds : D ⊆ M)
    (pos : GoodOutside k F M D) (check : Local k F M D) :
    ∃ A, Faces k A ∧ #A ≤ (k - 1) * #M + #D ∧ ∀ t ∈ F, Hits A t := by
  have b : 3 ≤ k := by omega
  exact thaw b size sub ds ((after_freeze b size sub pk mx ds pos check).x6_cover rank)

/-- Theorem 1. A private replacement is recomputed in the new packing at the second step. -/
theorem global_private_steps (rank : k = 3 ∨ 5 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : Packing k M)
    (mx : Maximum k F M) (test : Tested k F M) :
    ∃ A, Faces k A ∧ #A ≤ (k - 1) * #M ∧ ∀ t ∈ F, Hits A t := by
  have h : Frame k F M :=
    ⟨by omega,size,sub,pk,mx,test.1,testing size sub pk test⟩
  rw [Nat.mul_comm]
  exact h.x6_cover rank

/-- Explicit pair cover in the rank-three case. -/
theorem pairs_cover_triples (size : ∀ u ∈ F, #u = 3) (sub : M ⊆ F) (pk : Packing 3 M)
    (mx : Maximum 3 F M) (test : Tested 3 F M) :
    ∃ A, (∀ a ∈ A, #a = 2) ∧ #A ≤ 2 * #M ∧ ∀ t ∈ F, ∃ a ∈ A, a ⊆ t := by
  obtain ⟨B,h,b,c⟩ := global_private_steps (.inl rfl) size sub pk mx test
  exact ⟨B,fun a i => by have s := h a i;omega,b,c⟩

end PrivateCover.Full
