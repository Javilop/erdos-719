module

public import ApexClosure

/-! Unconditional reduction and covering theorems for the stated classes, and their applications to Erdős–Sauer. -/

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

theorem reduction_on_triples (o : Sets 3 F) (e : F.Nonempty) (p : Sets 2 D)
    (q : ∀ B ⊆ D, B.Nonempty → #B < #(ground B)) (s : ∀ t ∈ D, a ∉ t)
    (h : ∀ t ∈ F, a ∉ t → Hits D t) : Reduction 2 F := by
  apply triple_principle α F o e
  refine ⟨a,D,⟨p,?_⟩,s,h⟩
  intro B i j
  rw [values_id]
  exact q B i j

theorem triple_cover (o : Sets 3 F) (h : Apex F) : Joint 2 F :=
  apex_bound (triple_principle α) o h

def CoverSize (n : ℕ) (F : Family α) (m : ℕ) :=
  ∃ B, Sets n B ∧ (∀ t ∈ F, Hits B t) ∧ #B = m

def rankCover (n : ℕ) (F : Family α) :=
  if g : ∃ m, CoverSize n F m then Nat.find g else 0

theorem joint_optimal (h : Joint n F) :
    CoverSize n F (rankCover n F) ∧ rankCover n F ≤ n * rankPacking n F := by
  obtain ⟨A,u,v,B,b,e,f⟩ := h
  have p : #A ≤ rankPacking n F := le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr u,v⟩)
  have w : CoverSize n F #B := ⟨B,b,f,rfl⟩
  have q : ∃ m, CoverSize n F m := ⟨_,w⟩
  rw [rankCover,dite_eq_left q]
  exact ⟨Nat.find_spec q,(Nat.find_min' q w).trans (e.trans (Nat.mul_le_mul_left n p))⟩

theorem triple_bound (o : Sets 3 F) (h : Apex F) : rankCover 2 F ≤ 2 * rankPacking 2 F :=
  (joint_optimal (triple_cover o h)).2

theorem four_bound (o : Sets 4 F) (h : InForest F D) :
    coverNumber F ≤ 3 * packingNumber F :=
  forest_bound (triple_principle α) o h

theorem four_decomposition (h : F ⊆ W.powersetCard 3) (a : InForest (tetrahedra W F) D) :
    Decomposes W F :=
  forest_decomposition (triple_principle α) h a

theorem corollary_eight (o : Sets 4 F) (m : A ⊆ F) (l : Packing A)
    (a : ∀ t ∈ F, t ∉ A → ¬Packing (insert t A))
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) :
    coverNumber F ≤ 3 * packingNumber F :=
  maximal_bound (triple_principle α) o m l a d

theorem corollary_nine (p : Input F A S₀) (n : #A + #S₀ = packingNumber F)
    (e : Forest (endPairs (foldAll S₀))) (l : Contracts (foldAll S₀) ρ)
    (h : Projected A (foldAll S₀) ρ) : coverNumber F ≤ 3 * packingNumber F :=
  product_bound (triple_principle α) p n e l h

theorem eight_decomposition (h : F ⊆ W.powersetCard 3) (m : A ⊆ tetrahedra W F)
    (l : Packing A) (a : ∀ t ∈ tetrahedra W F, t ∉ A → ¬Packing (insert t A))
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) : Decomposes W F :=
  maximal_decomposition (triple_principle α) h m l a d

theorem nine_decomposition (h : F ⊆ W.powersetCard 3) (p : Input (tetrahedra W F) A S₀)
    (n : #A + #S₀ = packingNumber (tetrahedra W F)) (e : Forest (endPairs (foldAll S₀)))
    (l : Contracts (foldAll S₀) ρ) (b : Projected A (foldAll S₀) ρ) : Decomposes W F :=
  product_decomposition (triple_principle α) h p n e l b

theorem prefix_cover (o : Sets (n + 3) F) (p : PrefixLinks n F) : Joint (n + 2) F :=
  prefix_bound (triple_principle α) o p

theorem ordered_cover (o : Sets (n + 3) F) (p : OrderedTest n F weight) :
    Joint (n + 2) F :=
  ordered_bound (triple_principle α) o p

theorem ordered_partition (h : F ⊆ W.powersetCard (n + 2))
    (p : OrderedTest n (complete (n + 2) W F) weight) : Concludes (n + 2) W F :=
  ordered_decomposition (triple_principle α) h p

theorem prefix_partition (h : F ⊆ W.powersetCard (n + 2))
    (p : PrefixLinks n (complete (n + 2) W F)) : Concludes (n + 2) W F :=
  Joint.conclusion h (prefix_cover (fun _ i => (mem_complete.mp i).2.1) p)

end Representatives.Positions.Forests.ApexProof
