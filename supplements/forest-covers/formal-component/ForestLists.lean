module

public import ComponentGlobal

/-! Indexed lists of length three and four. The positions in each list are distinct, while their values after projection may coincide. Acyclicity for indexed edges uses strict expansion of every nonempty edge set. -/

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

def values (r₀ : ι → Row β) (π : β → α) (X : Finset ι) :=
  X.biUnion fun i => (r₀ i).image π

def Acyclic (r₀ : ι → Row β) (π : β → α) (X : Finset ι) :=
  ∀ Y ⊆ X, Y.Nonempty → #Y < #(values r₀ π Y)

def Forest (A : Family α) :=
  (∀ t ∈ A, #t = 2) ∧ Acyclic id id A

def demand (s : Row β) : ℕ := if #s = 4 then 2 else 1

def Counts (r₀ : ι → Row β) (X : Finset ι) :=
  ∀ i ∈ X, #(r₀ i) = 3 ∨ #(r₀ i) = 4

def Spacious (r₀ : ι → Row β) (π : β → α) (X : Finset ι) :=
  ∀ Y ⊆ X, Y.Nonempty → (∑ i ∈ Y, demand (r₀ i)) < #(values r₀ π Y)

def Tiling (s : Row β) (G : Family β) :=
  #G = demand s ∧ (∀ t ∈ G, t ⊆ s ∧ #t = 2) ∧
  ∀ t ∈ G, ∀ u ∈ G, t ≠ u → Disjoint t u

def batch (G : ι → Family β) (X : Finset ι) :=
  X.biUnion fun i => (G i).image (Prod.mk i)

def Select (r₀ : ι → Row β) (π : β → α) (X : Finset ι) (G : ι → Family β) :=
  (∀ i ∈ X, Tiling (r₀ i) (G i)) ∧ Acyclic Prod.snd π (batch G X)

def Feasible (r₀ : ι → Row β) (π : β → α) (X : Finset ι) :=
  ∃ G, Select r₀ π X G

omit [DecidableEq β] [DecidableEq ι] in
theorem mem_values : x ∈ values r₀ π X ↔ ∃ i ∈ X, ∃ y ∈ r₀ i, π y = x := by
  simp only [values,mem_biUnion,mem_image]

omit [DecidableEq β] [DecidableEq ι] in
theorem at_values (h : i₀ ∈ X) (m : x₀ ∈ r₀ i₀) : π x₀ ∈ values r₀ π X :=
  mem_values.mpr ⟨_,h,_,m,rfl⟩

omit [DecidableEq β] [DecidableEq ι] in
theorem values_mono (m : Y ⊆ X) : values r₀ π Y ⊆ values r₀ π X :=
  biUnion_subset_biUnion_of_subset_left _ m

omit [DecidableEq β] in
theorem values_union (r₀ : ι → Row β) (π : β → α) (X Y : Finset ι) :
    values r₀ π (X ∪ Y) = values r₀ π X ∪ values r₀ π Y := union_biUnion

omit [DecidableEq β] [DecidableEq ι] in
theorem values_comp (r₀ : ι → Row β) (π : β → α) (ρ : α → γ) (X : Finset ι) :
    values r₀ (ρ ∘ π) X = (values r₀ π X).image ρ := by
  simp only [values,biUnion_image,image_image]

omit [DecidableEq β] [DecidableEq ι] in
theorem values_single (r₀ : ι → Row β) (π : β → α) (i : ι) :
    values r₀ π {i} = (r₀ i).image π := by simp [values]

theorem values_id (A : Family α) : values id id A = ground A := by
  simp only [values,ground,id_eq,image_id]
  rfl

omit [DecidableEq β] [DecidableEq ι] in
theorem Acyclic.shrink (h : Acyclic r₀ π X) (m : Y ⊆ X) : Acyclic r₀ π Y :=
  fun _ i => h _ (i.trans m)

omit [DecidableEq β] [DecidableEq ι] in
theorem Spacious.shrink (h : Spacious r₀ π X) (m : Y ⊆ X) : Spacious r₀ π Y :=
  fun _ i => h _ (i.trans m)

omit [DecidableEq β] [DecidableEq ι] in
theorem Counts.shrink (h : Counts r₀ X) (m : Y ⊆ X) : Counts r₀ Y :=
  fun _ i => h _ (m i)

end Forests

end Representatives.Positions
