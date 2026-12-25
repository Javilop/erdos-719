module

public import ForestCollapse

/-! Counting positions rather than distinct list entries also handles the one-list case with a repeated value. In an all-four instance some value occurs just once. -/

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

def entries (r₀ : ι → Row β) (X : Finset ι) :=
  X.biUnion fun i => (r₀ i).image (Prod.mk i)

def Solitary (r₀ : ι → Row β) (π : β → α) (X : Finset ι) (i : ι) (x : β) :=
  ∀ j ∈ X, ∀ y ∈ r₀ j, π y = π x → j = i ∧ y = x

theorem mem_entries {z : ι × β} :
    z ∈ entries r₀ X ↔ z.1 ∈ X ∧ z.2 ∈ r₀ z.1 := by
  rcases z with ⟨i,x⟩
  simp [entries]

theorem entries_size (h : ∀ i ∈ X, #(r₀ i) = 4) : #(entries r₀ X) = #X * 4 := by
  have p : (X : Set ι).PairwiseDisjoint (fun i => (r₀ i).image (Prod.mk i)) := by
    intro i _ j _ n
    refine disjoint_left.mpr ?_
    intro z a b
    obtain ⟨_,_,rfl⟩ := mem_image.mp a
    obtain ⟨_,_,e⟩ := mem_image.mp b
    exact n (congrArg Prod.fst e.symm)
  rw [entries,card_biUnion p]
  apply sum_const_nat
  intro i m
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),h i m]

theorem solitary (d : Spacious r₀ π X) (h : ∀ i ∈ X, #(r₀ i) = 4) (m : X.Nonempty) :
    ∃ i ∈ X, ∃ x ∈ r₀ i, Solitary r₀ π X i x := by
  let f := fun z : ι × β => π z.2
  have v : (entries r₀ X : Set (ι × β)).MapsTo f (values r₀ π X) := by
    intro z a
    obtain ⟨b,c⟩ := mem_entries.mp a
    exact at_values b c
  have p : ∃ a ∈ values r₀ π X, #((entries r₀ X).filter fun z => f z = a) ≤ 1 := by
    by_contra! ng
    have q : ∀ a ∈ values r₀ π X, 2 ≤ #((entries r₀ X).filter fun z => f z = a) := ng
    have w := sum_le_sum q
    rw [←card_eq_sum_card_fiberwise v,sum_const,entries_size h] at w
    change #(values r₀ π X) * 2 ≤ #X * 4 at w
    have b := d _ (Subset.refl _) m
    rw [sum_const_nat (fun i a => show demand (r₀ i) = 2 from ite_eq_left (h i a))] at b
    omega
  obtain ⟨a,b,c⟩ := p
  obtain ⟨i,u,x,t,rfl⟩ := mem_values.mp b
  refine ⟨i,u,x,t,?_⟩
  intro j l y r e
  have z := card_le_one.mp c (j,y) (mem_filter.mpr ⟨mem_entries.mpr ⟨l,r⟩,e⟩)
    (i,x) (mem_filter.mpr ⟨mem_entries.mpr ⟨u,t⟩,rfl⟩)
  exact Prod.mk.inj z

omit [DecidableEq ι] [DecidableEq β] in
theorem Spacious.one (d : Spacious r₀ π X) (m : i₀ ∈ X) :
    demand (r₀ i₀) < #((r₀ i₀).image π) := by
  have q := d _ (singleton_subset_iff.mpr m) (singleton_nonempty i₀)
  rwa [values_single,sum_singleton] at q

end Forests

end Representatives.Positions
