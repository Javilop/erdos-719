module

public import ForestUnique

/-! Adjoining a leaf edge and lifting across one contracted pair. The indices of the edges are arbitrary. -/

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

omit [DecidableEq ι] [DecidableEq β] in
theorem acyclic_single (d : 1 < #((r₀ i₀).image π)) : Acyclic r₀ π {i₀} := by
  intro Y m a
  obtain ⟨j,l⟩ := a
  obtain rfl := mem_singleton.mp (m l)
  have f := Subset.antisymm m (singleton_subset_iff.mpr l)
  rwa [f,values_single,card_singleton]

omit [DecidableEq β] in
theorem Acyclic.leaf (d : Acyclic r₀ π X) (k : 1 < #((r₀ i₀).image π))
    (a : x₀ ∈ r₀ i₀) (b : π x₀ ∉ values r₀ π X) :
    Acyclic r₀ π (insert i₀ X) := by
  intro Y m h
  by_cases q : i₀ ∈ Y
  swap
  · exact d _ (fun j l => (mem_insert.mp (m l)).resolve_left (fun e => q (e ▸ l))) h
  have v : Y.erase i₀ ⊆ X := by
    intro j l
    obtain ⟨u,i⟩ := mem_erase.mp l
    exact (mem_insert.mp (m i)).resolve_left u
  by_cases r : (Y.erase i₀).Nonempty
  swap
  · have g : Y ⊆ {i₀} := by
      intro j l
      exact mem_singleton.mpr (by_contra fun ng => r ⟨j,mem_erase.mpr ⟨ng,l⟩⟩)
    exact acyclic_single k Y g h
  have p := d _ v r
  have u := card_erase_add_one q
  have s : insert (π x₀) (values r₀ π (Y.erase i₀)) ⊆ values r₀ π Y :=
    insert_subset (at_values q a) (values_mono (erase_subset _ _))
  have g := card_le_card s
  rw [card_insert_of_notMem (show π x₀ ∉ values r₀ π (Y.erase i₀) from
    fun t => b (values_mono v t))] at g
  omega

omit [DecidableEq β] in
theorem lift_pair (a : 1 < #((r₀ i₀).image π))
    (b : Acyclic r₀ (crush ((r₀ i₀).image π) z ∘ π) X) :
    Acyclic r₀ π (insert i₀ X) := by
  rw [←singleton_union]
  apply (acyclic_single a).lift _ b
  intro j m x h y k
  obtain rfl := mem_singleton.mp m
  rw [crush,crush,ite_eq_left (mem_image_of_mem π h),ite_eq_left (mem_image_of_mem π k)]

theorem choose_pair (h : 1 < #(s₀.image π)) :
    ∃ t ⊆ s₀, #t = 2 ∧ #(t.image π) = 2 := by
  obtain ⟨x,m⟩ := card_pos.mp ((show 0 < 1 by decide).trans h)
  obtain ⟨y,l,q⟩ := exists_mem_ne h x
  obtain ⟨a,i,rfl⟩ := mem_image.mp m
  obtain ⟨b,j,rfl⟩ := mem_image.mp l
  exact ⟨{b,a},insert_subset j (singleton_subset_iff.mpr i),
    card_pair_eq_two_iff.mpr (fun z => q (congrArg _ z)),
    by rw [image_insert,image_singleton,card_pair_eq_two_iff.mpr q]⟩

end Forests

end Representatives.Positions
