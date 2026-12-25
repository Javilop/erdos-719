module

public import ForestLeaf
public import ForestOrder

/-! The precise dependence of Corollaries 2, 8 and 9 on the triple principle. Corollary 10 is proved separately with no such premise. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

namespace Forests

variable {ι β γ : Type*} [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
  {X Y Z : Finset ι} {r₀ : ι → Row β} {π : β → α} {ρ : α → γ} {i₀ j₀ : ι}
  {f₀ : ι → Family β} {s₀ t₀ u₀ v₀ : Row β} {x₀ y₀ z₀ w₀ : β}

theorem forest_joint (u : TriplePrinciple α) (o : Sets 4 F) (h : InForest F A) :
    Joint 3 F :=
  prefix_bound u o h.prefix

theorem forest_bound (u : TriplePrinciple α) (o : Sets 4 F) (h : InForest F A) :
    coverNumber F ≤ 3 * packingNumber F :=
  (forest_joint u o h).bound

theorem maximal_bound (u : TriplePrinciple α) (o : Sets 4 F) (m : A ⊆ F) (l : Packing A)
    (a : ∀ t ∈ F, t ∉ A → ¬Packing (insert t A))
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) :
    coverNumber F ≤ 3 * packingNumber F := by
  obtain ⟨_,h⟩ := maximal_forest (fun _ x => o _ (m x)) (dominate_of_maximal o l a) d
  exact forest_bound u o h

theorem product_bound (u : TriplePrinciple α) (p : Input F A J) (n : #A + #J = packingNumber F)
    (e : Forest (endPairs (foldAll J))) (l : Contracts (foldAll J) ρ)
    (h : Projected A (foldAll J) ρ) :
    coverNumber F ≤ 3 * packingNumber F := by
  obtain ⟨_,v⟩ := product_forest p n e l h
  exact forest_bound u p.size v

theorem forest_decomposition (u : TriplePrinciple α) (h : C ⊆ W.powersetCard 3)
    (a : InForest (tetrahedra W C) A) : Decomposes W C :=
  from_cover h (forest_bound u (fun _ i => (mem_tetra.mp i).2.1) a)

theorem maximal_decomposition (u : TriplePrinciple α) (h : C ⊆ W.powersetCard 3)
    (m : A ⊆ tetrahedra W C) (l : Packing A)
    (a : ∀ t ∈ tetrahedra W C, t ∉ A → ¬Packing (insert t A))
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) :
    Decomposes W C :=
  from_cover h (maximal_bound u (fun _ i => (mem_tetra.mp i).2.1) m l a d)

theorem product_decomposition (u : TriplePrinciple α) (h : C ⊆ W.powersetCard 3)
    (p : Input (tetrahedra W C) A J) (n : #A + #J = packingNumber (tetrahedra W C))
    (e : Forest (endPairs (foldAll J))) (l : Contracts (foldAll J) ρ)
    (b : Projected A (foldAll J) ρ) : Decomposes W C :=
  from_cover h (product_bound u p n e l b)

end Forests

end Representatives.Positions
