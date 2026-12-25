module

public import ApexTickets

/-! Combining finite families of disjoint local packings with a shared pool of payments. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions.Forests.ApexProof
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F G D A B T J R Q M P E L U : Family α}
  {W X Y Z C H I K V S t u p q r s : Row α}
  {a b c d e f g h i j k l x y z v w a' b' c' x' y' : α} {m n : ℕ}

variable {A₀ : α → Family α} {n₀ : α → ℕ}

theorem Packed.many (o : Sets 3 F) (p : ∀ x ∈ X, Packed F (A₀ x) (n₀ x))
    (q : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → Clear (A₀ x) (A₀ z)) :
    Packed F (X.biUnion A₀) (∑ x ∈ X, n₀ x) := by
  refine ⟨?_,?_,?_⟩
  · intro t m
    obtain ⟨x,i,j⟩ := mem_biUnion.mp m
    exact (p _ i).rows j
  · intro t i v j n
    obtain ⟨x,m,k⟩ := mem_biUnion.mp i
    obtain ⟨z,l,w⟩ := mem_biUnion.mp j
    by_cases b : x = z
    · subst z;exact (p _ m).apart _ k _ w n
    exact lt_of_not_ge (fun r => q x m z l b t k ⟨v,w,r⟩)
  have d : Set.PairwiseDisjoint ↑X A₀ := by
    intro x m z l b
    apply disjoint_left.mpr
    intro t i j
    exact q x m z l b t i ⟨_,j,by rw [inter_self,o _ ((p _ m).rows i)];decide⟩
  rw [card_biUnion d]
  exact sum_congr rfl fun _ m => (p _ m).size

theorem Paid.many (p : ∀ x ∈ X, Paid (A₀ x) (n₀ x)) :
    Paid (X.biUnion A₀) (∑ x ∈ X, n₀ x) := by
  refine ⟨?_,card_biUnion_le.trans (sum_le_sum (fun _ m => (p _ m).cost))⟩
  intro t m
  obtain ⟨x,i,j⟩ := mem_biUnion.mp m
  exact (p _ i).pairs _ j

theorem Clear.many (p : ∀ x ∈ X, Clear (A₀ x) A) : Clear (X.biUnion A₀) A := by
  intro t m
  obtain ⟨x,i,j⟩ := mem_biUnion.mp m
  exact p x i _ j

theorem touches_many (p : Neighbour 2 (X.biUnion A₀) t) :
    ∃ x ∈ X, Neighbour 2 (A₀ x) t := by
  obtain ⟨u,i,j⟩ := p
  obtain ⟨x,l,m⟩ := mem_biUnion.mp i
  exact ⟨x,l,u,m,j⟩

theorem sum_units (p : S ⊆ X) : ∑ x ∈ X, unitAt S x = #S := by
  have h : X.filter (fun x => x ∈ S) = S := by
    ext x;rw [mem_filter];exact and_iff_right_of_imp (fun m => p m)
  unfold unitAt
  rw [←sum_filter,h]
  simp

end Representatives.Positions.Forests.ApexProof
