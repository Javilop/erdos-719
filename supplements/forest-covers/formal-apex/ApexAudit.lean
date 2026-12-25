module

public import ApexResults

/-! Public signatures for the direct proof. The first statement expands the assumptions and conclusion on the original finite families. -/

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


variable {γ : Type*} [DecidableEq γ] {ρ : α → γ} {S₀ : Parts α} {weight : α → ℕ}
  {σ : α → α} {v₀ : ℕ → α} {P₀ : Row α}

theorem checkMain (o : ∀ t ∈ F, #t = 3) (e : F.Nonempty) (p : ∀ q ∈ D, #q = 2)
    (q : ∀ U ⊆ D, U.Nonempty → #U < #(U.biUnion id)) (s : ∀ q ∈ D, a ∉ q)
    (h : ∀ t ∈ F, a ∉ t → ∃ q ∈ D, q ⊆ t) :
    ∃ A ⊆ F, A.Nonempty ∧ (∀ t ∈ A, ∀ u ∈ A, t ≠ u → #(t ∩ u) < 2) ∧
      ∃ B, (∀ q ∈ B, #q = 2) ∧ #B ≤ 2 * #A ∧
        ∀ t ∈ F, (∃ u ∈ A, 2 ≤ #(t ∩ u)) → ∃ q ∈ B, q ⊆ t :=
  reduction_on_triples o e p q s h

theorem checkPrinciple (α : Type*) [DecidableEq α] : TriplePrinciple α :=
  triple_principle α

theorem checkJoint (o : Sets 3 F) (h : Apex F) :
    ∃ A ⊆ F, SeparatedRows 2 A ∧ ∃ B, Sets 2 B ∧ #B ≤ 2 * #A ∧ ∀ t ∈ F, Hits B t :=
  triple_cover o h

theorem checkTriple (o : Sets 3 F) (h : Apex F) : rankCover 2 F ≤ 2 * rankPacking 2 F :=
  triple_bound o h

theorem checkForest (o : Sets 4 F) (h : Forest D ∧ ∀ t ∈ F, ∃ q ∈ D, q ⊆ t) :
    coverNumber F ≤ 3 * packingNumber F :=
  four_bound o h

theorem checkApplication (h : F ⊆ W.powersetCard 3) (g : InForest (tetrahedra W F) D) :
    ∃ B, Partition W F B ∧ #B + 3 * packingNumber (tetrahedra W F) = #F ∧ #B ≤ exThree W :=
  four_decomposition h g

theorem checkCorEight (o : Sets 4 F) (m : A ⊆ F) (l : Packing A)
    (a : ∀ t ∈ F, t ∉ A → ¬Packing (insert t A))
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) :
    coverNumber F ≤ 3 * packingNumber F :=
  corollary_eight o m l a d

theorem checkCorNine (p : Input F A S₀) (n : #A + #S₀ = packingNumber F)
    (e : Forest (endPairs (foldAll S₀))) (l : Contracts (foldAll S₀) ρ)
    (h : Projected A (foldAll S₀) ρ) : coverNumber F ≤ 3 * packingNumber F :=
  corollary_nine p n e l h

theorem checkEightPartition (h : F ⊆ W.powersetCard 3) (m : A ⊆ tetrahedra W F)
    (l : Packing A) (a : ∀ t ∈ tetrahedra W F, t ∉ A → ¬Packing (insert t A))
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) : Decomposes W F :=
  eight_decomposition h m l a d

theorem checkNinePartition (h : F ⊆ W.powersetCard 3) (p : Input (tetrahedra W F) A S₀)
    (n : #A + #S₀ = packingNumber (tetrahedra W F)) (e : Forest (endPairs (foldAll S₀)))
    (l : Contracts (foldAll S₀) ρ) (b : Projected A (foldAll S₀) ρ) : Decomposes W F :=
  nine_decomposition h p n e l b

theorem checkPrefix (o : Sets (n + 3) F)
    (p : ∀ B ⊆ F, B.Nonempty → ∃ H, #H = n ∧ (link B H).Nonempty ∧ Apex (link B H)) :
    Joint (n + 2) F :=
  prefix_cover o p

theorem checkOrder (o : Sets (n + 3) F)
    (h : ∀ H, #H = n → (firstLink F weight H).Nonempty → Apex (firstLink F weight H)) :
    Joint (n + 2) F :=
  ordered_cover (weight := weight) o h

theorem checkOrderedPartition (h : F ⊆ W.powersetCard (n + 2))
    (p : OrderedTest n (complete (n + 2) W F) weight) : Concludes (n + 2) W F :=
  ordered_partition h p

theorem checkPrefixPartition (h : F ⊆ W.powersetCard (n + 2))
    (p : PrefixLinks n (complete (n + 2) W F)) : Concludes (n + 2) W F :=
  prefix_partition h p

theorem checkMatching (o : Expands G) (a : V ⊆ ground G) (d : Forest (induced G V))
    (n : z ∉ V) : ∃ J R, Extension G V J R ∧ z ∉ ground (J ∪ R) :=
  complete_matching o a d n

theorem checkPath (h : Strip G a b n v₀) : n = 3 ∨ n = 5 :=
  h.length

theorem checkLeaf (p : Seed F a D) (e : Tip D x b) (f : Tip D y d)
    (u : y ≠ b) : y ∉ ground (star F x) :=
  p.no_tip e f u

theorem checkCrossing (o : Hard F) (e : y ∉ ground (star F x)) (d : x ≠ y)
    (h : Short (star F x) a b i j k) (q : HasPath (star F y) a b)
    (u : j ∉ ground (star F b)) : ({i,j} : Row α) ∉ inside (star F y) a b :=
  o.private_edge e d h q u

theorem checkTerminal (o : Hard F) (e : y ∉ ground (star F x)) (d : x ≠ y)
    (h : Long (star F x) a b i j k l w) (q : HasPath (star F y) a b) :
    ({i,j} : Row α) ∉ inside (star F y) a b :=
  o.terminal e d h q

theorem checkSingle (h : Hub F a y c {x}) (s : Short (star F x) a y i j k) :
    c ≠ i ∧ c ≠ j ∧ c ≠ k :=
  h.single_short s

theorem checkReserve (r : Routes F a y c X Z H σ) :
    #(reserve F a y c X) ≤ #(extended (star F y) a c X H) + #Z ∧
    (#(reserve F a y c X) = #(extended (star F y) a c X H) + #Z →
      c ∈ ground (reserve F a y c X) ∧ ∀ x ∈ Z, Absent (star F y) c (σ x)) :=
  r.bounds

theorem checkCost (s : Stage F a y c X Z H σ J R)
    (u : P₀ ⊆ X) (v : #P₀ ≤ 1) (g : ∀ x ∈ X, Issued F a y c X Z H σ J R P₀ x) :
    2*#J + #(retained a c R) + #X + #Z + #P₀ + #(external X a c R) <
      2 + #(external X a c R ∪ reserve F a y c X) :=
  s.estimate u v g

theorem checkMixed (s : Stage F a y c X Z H σ J R) (u : H = ∅)
    (v : 1 ≤ #H + #(missed X H (J ∪ R))) : Z = ∅ :=
  s.no_longs u v

end Representatives.Positions.Forests.ApexProof
