module

public import ApexMany

/-! Assemble the leaf entries. Only a private path label outside the ordinary graph can be released. -/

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

structure Book (F : Family α) (a y c : α) (X Z H : Row α) (σ : α → α) (J R : Family α)
    (P₀ : Row α) (δ : α → Entry α) : Prop where
  stage : Stage F a y c X Z H σ J R
  bonus : P₀ ⊆ X
  count : #P₀ ≤ 1
  ok : ∀ x ∈ X, Ticket F a y c X Z H σ J R P₀ x (δ x)

def refunds (X : Row α) (δ : α → Entry α) := X.biUnion (fun x => (δ x).released)

def charges (F : Family α) (a y c : α) (X : Row α) (R : Family α) (δ : α → Entry α) :=
  external X a c R ∪ (reserve F a y c X \ refunds X δ)

def pool (F : Family α) (a y c : α) (X : Row α) (R : Family α) (δ : α → Entry α) :=
  boundary a y c ∪ charges F a y c X R δ

def packedAt (X : Row α) (δ : α → Entry α) := X.biUnion (fun x => cone x (δ x).marks)

def paidAt (X : Row α) (δ : α → Entry α) := X.biUnion (fun x => (δ x).labels)

theorem Stage.book (s : Stage F a y c X Z H σ J R) (u : P₀ ⊆ X) (v : #P₀ ≤ 1)
    (g : ∀ x ∈ X, Issued F a y c X Z H σ J R P₀ x) :
    ∃ δ, Book F a y c X Z H σ J R P₀ δ := by
  have f : ∀ x, ∃ d, x ∈ X → Ticket F a y c X Z H σ J R P₀ x d := by
    intro x
    by_cases m : x ∈ X
    · obtain ⟨d,h⟩ := g _ m
      exact ⟨_,fun _ => h⟩
    exact ⟨⟨∅,∅,∅⟩,fun i => False.elim (m i)⟩
  exact ⟨fun x => Classical.choose (f x),s,u,v,fun x => Classical.choose_spec (f x)⟩

theorem Book.releases (b : Book F a y c X Z H σ J R P₀ δ) :
    refunds X δ ⊆ reserve F a y c X := by
  intro t i
  obtain ⟨x,m,n⟩ := mem_biUnion.mp i
  exact b.stage.hub.has_path m ((b.ok _ m).returns.own n)

theorem Book.refund_size (b : Book F a y c X Z H σ J R P₀ δ) :
    #(refunds X δ) = ∑ x ∈ X, #(δ x).released := by
  apply card_biUnion
  intro x m z n d
  exact ((b.ok z n).returns.private_to _ m d).mono_left (b.ok x m).returns.own

theorem Book.ledger (b : Book F a y c X Z H σ J R P₀ δ) :
    Desk (star F y) y X (regular X a c J R) (pool F a y c X R δ)
      (2 + #(charges F a y c X R δ)) := by
  apply b.stage.ledger
  apply disjoint_left.mpr
  intro t i j
  obtain ⟨x,m,n⟩ := mem_biUnion.mp j
  exact disjoint_left.mp (b.ok _ m).returns.safe i n

theorem Book.paid (b : Book F a y c X Z H σ J R P₀ δ) (m : x ∈ X) :
    grants F a y c x (δ x).released ∪ (δ x).labels ⊆ pool F a y c X R δ ∪ paidAt X δ := by
  intro t i
  rcases mem_union.mp i with j | j
  swap
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,m,j⟩)
  apply mem_union_left
  rcases mem_union.mp j with k | k
  · exact mem_union_left _ k
  obtain ⟨v,u⟩ := mem_sdiff.mp k
  refine mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨b.stage.hub.has_path m v,?_⟩))
  intro e
  obtain ⟨z,l,w⟩ := mem_biUnion.mp e
  by_cases d : x = z
  · subst z;exact u w
  exact disjoint_left.mp ((b.ok _ l).returns.private_to x m d) v w

end Representatives.Positions.Forests.ApexProof
