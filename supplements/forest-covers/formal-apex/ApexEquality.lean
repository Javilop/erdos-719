module

public import ApexScore

/-! Failure forces equality in the reserve count and in the bound on discarded matches. -/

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

variable {σ : α → α} {P₀ : Row α} {δ : α → Entry α}

structure Tight (F : Family α) (a y c : α) (X Z H : Row α) (σ : α → α)
    (J R : Family α) : Prop where
  at_c : c ∈ ground (reserve F a y c X)
  long_absent : ∀ x ∈ Z, Absent (star F y) c (σ x)
  unpaid : Disjoint (external X a c R) (reserve F a y c X)
  missed_at_most : #H + #(missed X H (J ∪ R)) ≤ 1

theorem Stage.limit (s : Stage F a y c X Z H σ J R)
    (u : P₀ ⊆ X) (v : #P₀ ≤ 1) (g : ∀ x ∈ X, Issued F a y c X Z H σ J R P₀ x) :
    #H + #(missed X H (J ∪ R)) + #P₀ ≤ 1 ∧
      (1 ≤ #H + #(missed X H (J ∪ R)) → Tight F a y c X Z H σ J R) := by
  have f := s.estimate u v g
  have q := s.outer_bound
  have d := s.extension.balance
  have p := s.routes.bounds.1
  have r := card_union_le (external X a c R) (reserve F a y c X)
  refine ⟨by omega,fun l => ?_⟩
  have w := s.routes.bounds.2 (by omega)
  exact ⟨w.1,w.2,card_union_eq_card_add_card.mp (by omega),by omega⟩

theorem Stage.improved (s : Stage F a y c X Z H σ J R) (m : z ∈ X)
    (u : 1 ≤ #H + #(missed X H (J ∪ R)))
    (g : ∀ x ∈ X, Issued F a y c X Z H σ J R {z} x) : False := by
  have f := (s.limit (singleton_subset_iff.mpr m) (card_singleton _).le g).1
  rw [card_singleton] at f
  omega

end Representatives.Positions.Forests.ApexProof
