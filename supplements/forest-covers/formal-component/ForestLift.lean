module

public import ForestLists

/-! A forest of collapsed edges accounts for at least one lost point per edge. This permits lifting forests through arbitrary identifications, including simultaneous contractions of many trees. -/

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

def Collapsed (r₀ : ι → Row β) (π : β → α) (ρ : α → γ) (X : Finset ι) :=
  ∀ i ∈ X, ∀ x ∈ r₀ i, ∀ y ∈ r₀ i, ρ (π x) = ρ (π y)

omit [DecidableEq ι] [DecidableEq β] [DecidableEq α] [DecidableEq γ] in
theorem Collapsed.shrink (h : Collapsed r₀ π ρ X) (m : Y ⊆ X) : Collapsed r₀ π ρ Y :=
  fun _ i => h _ (m i)

omit [DecidableEq ι] [DecidableEq β] in
theorem Acyclic.one (p : Acyclic r₀ π X) (m : i₀ ∈ X) :
    1 < #((r₀ i₀).image π) := by
  have h := p _ (singleton_subset_iff.mpr m) (singleton_nonempty i₀)
  rwa [values_single,card_singleton] at h

omit [DecidableEq ι] [DecidableEq β] in
theorem Collapsed.count (d : Collapsed r₀ π ρ X) (p : Acyclic r₀ π X)
    (m : values r₀ π X ⊆ W) : #X + #(W.image ρ) ≤ #W := by
  let R := fun (y : γ) (i : ι) => y ∈ (r₀ i).image (ρ ∘ π)
  have f : ∀ y ∈ W.image ρ, #(X.filter (R y)) + 1 ≤ #(W.filter fun x => ρ x = y) := by
    intro y h
    obtain ⟨x,a,rfl⟩ := mem_image.mp h
    by_cases q : (X.filter (R (ρ x))).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp q,card_empty]
      exact card_pos.mpr ⟨_,mem_filter.mpr ⟨a,rfl⟩⟩
    refine (p _ (filter_subset _ _) q).trans_le (card_le_card ?_)
    intro z l
    obtain ⟨i,k,b,c,rfl⟩ := mem_values.mp l
    obtain ⟨g,e⟩ := mem_filter.mp k
    obtain ⟨u,j,v⟩ := mem_image.mp e
    exact mem_filter.mpr ⟨m (at_values g c),(d _ g b c u j).trans v⟩
  have h := sum_le_sum f
  rw [sum_add_distrib,←card_eq_sum_card_image ρ W,count_relation (W.image ρ) X R] at h
  have v : ∀ i ∈ X, 1 ≤ #((W.image ρ).filter fun y => R y i) := by
    intro i a
    obtain ⟨x,b⟩ := card_pos.mp ((show 0 < 1 by decide).trans (p.one a))
    obtain ⟨u,l,rfl⟩ := mem_image.mp b
    exact card_pos.mpr ⟨ρ (π u),mem_filter.mpr ⟨mem_image_of_mem _ (m (at_values a l)),
      mem_image.mpr ⟨_,l,rfl⟩⟩⟩
  have z := (Nat.add_le_add_right (sum_le_sum v) _).trans h
  simpa only [←card_eq_sum_ones] using z

omit [DecidableEq β] in
theorem Acyclic.lift (p : Acyclic r₀ π X) (d : Collapsed r₀ π ρ X)
    (q : Acyclic r₀ (ρ ∘ π) Y) : Acyclic r₀ π (X ∪ Y) := by
  intro Z h l
  let A := Z ∩ X
  have a : A ⊆ X := inter_subset_right
  have b : A ⊆ Z := inter_subset_left
  have k : Z \ A ⊆ Y := by
    intro i m
    obtain ⟨v,w⟩ := mem_sdiff.mp m
    exact (mem_union.mp (h v)).resolve_left (fun f => w (mem_inter.mpr ⟨v,f⟩))
  by_cases z : (Z \ A).Nonempty
  swap
  · have e : Z ⊆ X := fun i m => by_contra fun ng =>
      z ⟨_,mem_sdiff.mpr ⟨m,fun j => ng (mem_inter.mp j).2⟩⟩
    exact p _ e l
  have f := (q _ k z).trans_le
    (card_le_card (values_mono (r₀ := r₀) (π := ρ ∘ π) (sdiff_subset (s := Z) (t := A))))
  rw [values_comp] at f
  have g := (d.shrink a).count (p.shrink a) (values_mono b)
  have j := card_sdiff_add_card_eq_card b
  omega

end Forests

end Representatives.Positions
