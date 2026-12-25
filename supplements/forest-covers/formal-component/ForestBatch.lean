module

public import ForestLists

/-! Choosing pairs on indexed positions. Tags keep different occurrences of the same list distinct in every count. -/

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

theorem mem_batch {z : ι × Row β} : z ∈ batch f₀ X ↔ z.1 ∈ X ∧ z.2 ∈ f₀ z.1 := by
  rcases z with ⟨i,t⟩
  simp [batch]

theorem batch_add (m : i₀ ∈ X) (l : t₀ ∈ f₀ i₀) : (i₀,t₀) ∈ batch f₀ X :=
  mem_batch.mpr ⟨m,l⟩

theorem batch_subset (m : Y ⊆ X) : batch f₀ Y ⊆ batch f₀ X :=
  biUnion_subset_biUnion_of_subset_left _ m

theorem batch_size (h : ∀ i ∈ X, Tiling (r₀ i) (f₀ i)) :
    #(batch f₀ X) = ∑ i ∈ X, demand (r₀ i) := by
  have p : (X : Set ι).PairwiseDisjoint (fun i => (f₀ i).image (Prod.mk i)) := by
    intro i _ j _ n
    refine disjoint_left.mpr ?_
    intro z a b
    obtain ⟨_,_,rfl⟩ := mem_image.mp a
    obtain ⟨_,_,e⟩ := mem_image.mp b
    exact n (congrArg Prod.fst e.symm)
  rw [batch,card_biUnion p]
  apply sum_congr rfl
  intro i m
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)]
  exact (h i m).1

theorem batch_nonempty (h : ∀ i ∈ X, Tiling (r₀ i) (f₀ i)) (m : X.Nonempty) :
    (batch f₀ X).Nonempty := by
  obtain ⟨i,a⟩ := m
  have e : 0 < #(f₀ i) := by rw [(h i a).1,demand];split <;> decide
  obtain ⟨_,k⟩ := card_pos.mp e
  exact ⟨_,batch_add a k⟩

theorem Select.shrink (h : Select r₀ π X f₀) (m : Y ⊆ X) : Select r₀ π Y f₀ :=
  ⟨fun _ a => h.1 _ (m a),h.2.shrink (batch_subset m)⟩

theorem Select.spacious (h : Select r₀ π X f₀) : Spacious r₀ π X := by
  intro Y m a
  have d := h.shrink m
  rw [←batch_size d.1]
  refine (d.2 _ (Subset.refl _) (batch_nonempty d.1 a)).trans_le (card_le_card ?_)
  intro x l
  obtain ⟨z,k,y,b,rfl⟩ := mem_values.mp l
  obtain ⟨i,j⟩ := mem_batch.mp k
  exact at_values i (((d.1 _ i).2.1 _ j).1 b)

theorem batch_join {g : ι → Family β} (m : Disjoint X Y) :
    batch (fun i => if i ∈ X then f₀ i else g i) (X ∪ Y) = batch f₀ X ∪ batch g Y := by
  ext z
  simp only [mem_union,mem_batch]
  by_cases a : z.1 ∈ X
  · have b := disjoint_left.mp m a
    simp [a,b]
  simp [a]

theorem select_join {g : ι → Family β} (m : Disjoint X Y)
    (a : ∀ i ∈ X, Tiling (r₀ i) (f₀ i)) (b : ∀ i ∈ Y, Tiling (r₀ i) (g i))
    (p : Acyclic Prod.snd π (batch f₀ X ∪ batch g Y)) :
    Feasible r₀ π (X ∪ Y) := by
  refine ⟨fun i => if i ∈ X then f₀ i else g i,?_,by rw [batch_join m];exact p⟩
  intro i l
  dsimp only
  split
  next h => exact a i h
  next h => exact b i ((mem_union.mp l).resolve_left h)

end Forests

end Representatives.Positions
