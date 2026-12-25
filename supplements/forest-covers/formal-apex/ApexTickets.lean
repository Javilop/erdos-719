module

public import ApexUnique

/-! An entry records packed link edges, additional payments and released reserve labels. Its inequality uses the actual cardinalities. -/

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

variable {σ : α → α} {P₀ : Row α} {H₀ : Family α} {k₀ : ℕ}

structure Entry (α : Type*) where
  marks : Family α
  labels : Family α
  released : Family α

def grants (F : Family α) (a y c x : α) (D : Family α) :=
  boundary a y c ∪ (inside (star F x) a y \ D)

structure Returnable (F : Family α) (a y c : α) (X : Row α) (x : α) (D : Family α) : Prop where
  own : D ⊆ inside (star F x) a y
  safe : Disjoint (mainGraph (star F y) a c X) D
  private_to : ∀ z ∈ X, z ≠ x → Disjoint (inside (star F z) a y) D

def unitAt (S : Row α) (x : α) : ℕ := if x ∈ S then 1 else 0

def baseCost (X Z P₀ : Row α) (a c : α) (J R : Family α) (x : α) :=
  1 + unitAt Z x + unitAt P₀ x + 2 * unitAt (usedAt X (selected a c J R)) x

def extraCredit (X : Row α) (a c : α) (R : Family α) (x : α) :=
  unitAt (usedAt X (retained a c R)) x

structure Ticket (F : Family α) (a y c : α) (X Z H : Row α) (σ : α → α) (J R : Family α)
    (P₀ : Row α) (x : α) (d : Entry α) : Prop where
  plan : LeafPlan F x y (regular X a c J R) (grants F a y c x d.released)
    d.marks d.labels #d.marks #d.labels
  positive : d.marks.Nonempty
  ownership : ∀ t ∈ d.marks, Tagged F a y X Z H σ (J ∪ R) P₀ x t
  returns : Returnable F a y c X x d.released
  separate : Disjoint (external X a c R) d.released
  score : #d.labels + baseCost X Z P₀ a c J R x ≤
    2 * #d.marks + #d.released + extraCredit X a c R x

def Issued (F : Family α) (a y c : α) (X Z H : Row α) (σ : α → α) (J R : Family α)
    (P₀ : Row α) (x : α) :=
  ∃ d, Ticket F a y c X Z H σ J R P₀ x d

theorem Returnable.none : Returnable F a y c X x ∅ :=
  ⟨empty_subset _,disjoint_empty_right _,fun _ _ _ => disjoint_empty_right _⟩

theorem Issued.of_spot (p : Spot (star F x) y M H₀ E C m k₀)
    (u : H₀ ⊆ grants F a y c x D) (v : Free (regular X a c J R) y M)
    (n : 0 < m) (t : ∀ q ∈ M, Tagged F a y X Z H σ (J ∪ R) P₀ x q)
    (r : Returnable F a y c X x D) (q : Disjoint (external X a c R) D)
    (b : k₀ + baseCost X Z P₀ a c J R x ≤ 2*m + #D + extraCredit X a c R x) :
    Issued F a y c X Z H σ J R P₀ x := by
  have g := p.realize u v
  have l := g.paid.cost
  have z := g.batch.count
  refine ⟨⟨M,_,D⟩,⟨⟨g.batch.subset,g.batch.matchset,rfl⟩,
    ⟨g.paid.pairs,le_rfl⟩,v,g.close,g.tags⟩,card_pos.mp (by simpa only [z] using n),t,r,q,?_⟩
  change #(E ∪ spokes x (C.erase x)) + _ ≤ 2*#M + #D + _
  omega

theorem tags_two (u : Tagged F a y X Z H σ A P₀ x t) (v : Tagged F a y X Z H σ A P₀ x s) :
    ∀ q ∈ ({t,s} : Family α), Tagged F a y X Z H σ A P₀ x q := by
  intro _ m
  rcases mem_insert.mp m with rfl | m
  · exact u
  exact (mem_singleton.mp m).symm ▸ v

theorem tags_three (u : Tagged F a y X Z H σ A P₀ x t) (v : Tagged F a y X Z H σ A P₀ x s)
    (w : Tagged F a y X Z H σ A P₀ x p) :
    ∀ q ∈ ({t,s,p} : Family α), Tagged F a y X Z H σ A P₀ x q := by
  intro _ m
  rcases mem_insert.mp m with rfl | m
  · exact u
  exact tags_two v w _ m

end Representatives.Positions.Forests.ApexProof
