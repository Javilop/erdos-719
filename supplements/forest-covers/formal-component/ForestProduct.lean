module

public import ForestProductLists

/-! The forest supplied by the projected product criterion meets every row. The proof uses maximality only to rule out an insertion at untouched positions. -/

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

def Contracts (P : Parts α) (ρ : α → γ) :=
  ∀ g ∈ P, ∀ x ∈ g.2, ∀ y ∈ g.2, ρ x = ρ y

omit [DecidableEq γ] in
theorem Contracts.collapse (h : Contracts P ρ) : Collapsed id id ρ (endPairs P) := by
  intro t m
  obtain ⟨g,i,rfl⟩ := mem_image.mp m
  exact h g i

theorem touches_or_blocks (p : Groups F A P) (m : Marks A mark)
    (n : #A + #P = packingNumber F) (a : t ∈ F) :
    (∃ u ∈ A, Touch t u) ∨ Blocked P t := by
  by_cases q : Blocked P t
  · exact .inr q
  have o := p.attach m
  have v := maximum_stable o (by rw [m.count,n])
  obtain ⟨_,i,j⟩ := v.owned a q
  obtain ⟨u,b,rfl⟩ := mem_image.mp i
  rw [m.owner_eq b] at j
  exact .inl ⟨u,b,j⟩

theorem groups_forest (p : Groups F A P) (n : #A + #P = packingNumber F)
    (e : Forest (endPairs P)) (l : Contracts P ρ) (h : Projected A P ρ) :
    ∃ D, InForest F D := by
  obtain ⟨_,m⟩ := h.marks
  obtain ⟨f,c⟩ := feasible (form_sizes p) (projected_spacious p h)
  refine ⟨_,c.lift e l.collapse,?_⟩
  intro t a
  rcases touches_or_blocks p m n a with ⟨u,b,w⟩ | ⟨g,i,q⟩
  · have j : Sum.inl u ∈ A.disjSum P := inl_mem_disjSum.mpr b
    obtain ⟨_,k,s⟩ := (c.1 _ j).hit (p.four b) w.flip
    exact ⟨_,mem_union_right _ (mem_raw.mpr ⟨_,j,k⟩),s⟩
  by_cases r : g.1 ⊆ t
  · have j : Sum.inr g ∈ A.disjSum P := inr_mem_disjSum.mpr i
    obtain ⟨_,k,s⟩ := (c.1 _ j).full r
    exact ⟨_,mem_union_right _ (mem_raw.mpr ⟨_,j,k⟩),s⟩
  obtain ⟨_,b,d⟩ := not_subset.mp r
  exact ⟨_,mem_union_left _ (mem_image_of_mem _ i),
    subset_union_right.trans (q.quad_sub (p.pair _ i) b d)⟩

theorem product_forest (p : Input F A J) (n : #A + #J = packingNumber F)
    (e : Forest (endPairs (foldAll J))) (l : Contracts (foldAll J) ρ)
    (h : Projected A (foldAll J) ρ) :
    ∃ D, InForest F D :=
  groups_forest p.attach (by rw [p.count,n]) e l h

end Forests

end Representatives.Positions
