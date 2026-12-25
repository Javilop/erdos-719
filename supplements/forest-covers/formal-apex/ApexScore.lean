module

public import ApexAssemble

/-! The central estimate with every unit accounted for. A retained outside edge already in the reserve improves the estimate by one. -/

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

omit [DecidableEq α] in
theorem sum_twice (X : Row α) (f : α → ℕ) :
    ∑ x ∈ X, 2 * f x = 2 * ∑ x ∈ X, f x := by simp only [Nat.two_mul,sum_add_distrib]

theorem Book.sum_cost (b : Book F a y c X Z H σ J R P₀ δ) :
    ∑ x ∈ X, baseCost X Z P₀ a c J R x =
      #X + #Z + #P₀ + 2*#(usedAt X (selected a c J R)) := by
  have v : usedAt X (selected a c J R) ⊆ X := inter_subset_left
  unfold baseCost
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_twice,
    sum_units b.stage.routes.longs,sum_units b.bonus,sum_units v]
  simp

theorem Book.score (b : Book F a y c X Z H σ J R P₀ δ) :
    (∑ x ∈ X, #(δ x).labels) + (#X + #Z + #P₀ + 2*#(usedAt X (selected a c J R))) ≤
      2*(∑ x ∈ X, #(δ x).marks) + #(refunds X δ) + #(usedAt X (retained a c R)) := by
  have g : usedAt X (retained a c R) ⊆ X := inter_subset_left
  have v := sum_le_sum (s := X) (fun _ m => (b.ok _ m).score)
  unfold extraCredit at v
  rw [sum_add_distrib,b.sum_cost,sum_add_distrib,sum_add_distrib,sum_twice,
    ←b.refund_size,sum_units g] at v
  exact v

theorem Book.paid_union (b : Book F a y c X Z H σ J R P₀ δ) :
    #(charges F a y c X R δ) + #(refunds X δ) = #(external X a c R ∪ reserve F a y c X) := by
  have u : Disjoint (external X a c R) (refunds X δ) := by
    apply disjoint_left.mpr
    intro t i j
    obtain ⟨_,m,n⟩ := mem_biUnion.mp j
    exact disjoint_left.mp (b.ok _ m).separate i n
  have l : Disjoint (charges F a y c X R δ) (refunds X δ) :=
    disjoint_union_left.mpr ⟨u,disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2⟩
  rw [←card_union_of_disjoint l,charges,union_assoc,sdiff_union_of_subset b.releases]

theorem Book.final_score (b : Book F a y c X Z H σ J R P₀ δ) :
    2*#J + #(retained a c R) + #X + #Z + #P₀ + #(external X a c R) <
      2 + #(external X a c R ∪ reserve F a y c X) := by
  have u := b.stage.inner_count
  have v := b.stage.extra_count
  have l := b.paid_union
  have s := b.score
  have d := b.deficit
  unfold external at *
  unfold regular at d
  omega

theorem Stage.estimate (s : Stage F a y c X Z H σ J R)
    (u : P₀ ⊆ X) (v : #P₀ ≤ 1) (g : ∀ x ∈ X, Issued F a y c X Z H σ J R P₀ x) :
    2*#J + #(retained a c R) + #X + #Z + #P₀ + #(external X a c R) <
      2 + #(external X a c R ∪ reserve F a y c X) := by
  obtain ⟨_,b⟩ := s.book u v g
  exact b.final_score

end Representatives.Positions.Forests.ApexProof
