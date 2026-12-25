module

public import ForestAdd

/-! Lifting the induction through a tight group or a chosen three-position list. -/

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

theorem batch_inside (h : ∀ i ∈ X, Tiling (r₀ i) (f₀ i)) :
    values Prod.snd π (batch f₀ X) ⊆ values r₀ π X := by
  intro x l
  obtain ⟨z,k,y,b,rfl⟩ := mem_values.mp l
  obtain ⟨i,j⟩ := mem_batch.mp k
  exact at_values i (((h _ i).2.1 _ j).1 b)

theorem crush_batch (h : ∀ i ∈ X, Tiling (r₀ i) (f₀ i)) :
    Collapsed Prod.snd π (crush (values r₀ π X) z) (batch f₀ X) := by
  intro i a x b y c
  have v := batch_inside (π := π) h
  have r := v (at_values a b)
  have s := v (at_values a c)
  rw [crush,crush,ite_eq_left r,ite_eq_left s]

theorem recombine (a : Feasible r₀ π Y)
    (b : Feasible r₀ (crush (values r₀ π Y) z ∘ π) (X \ Y)) (q : Y ⊆ X) :
    Feasible r₀ π X := by
  obtain ⟨f,c⟩ := a
  obtain ⟨g,d⟩ := b
  have m : Disjoint Y (X \ Y) := disjoint_left.mpr fun _ l i => (mem_sdiff.mp i).2 l
  have p := select_join m c.1 d.1 (c.2.lift (crush_batch c.1) d.2)
  rwa [union_sdiff_of_subset q] at p

theorem batch_left (t : Row β) (i : ι) :
    batch (fun _ => ({t} : Family β)) {i} = {(i,t)} := by
  simp [batch]

theorem attach_three (m : i₀ ∈ X) (k : #(r₀ i₀) = 3) (q : t₀ ⊆ r₀ i₀)
    (t : #t₀ = 2) (u : #(t₀.image π) = 2)
    (b : Feasible r₀ (crush (t₀.image π) z ∘ π) (X.erase i₀)) :
    Feasible r₀ π X := by
  obtain ⟨f,c⟩ := b
  have d : Disjoint {i₀} (X.erase i₀) := by simp
  have e : ∀ i ∈ ({i₀} : Finset ι), Tiling (r₀ i) {t₀} := by
    intro i a
    obtain rfl := mem_singleton.mp a
    simp [Tiling,demand,k,q,t]
  have r := select_join (f₀ := fun _ => {t₀}) (π := π) d e c.1 (by
    rw [batch_left,singleton_union]
    exact lift_pair (r₀ := Prod.snd) (π := π) (i₀ := (i₀,t₀)) (z := z) (X := batch f (X.erase i₀))
      (show 1 < #(t₀.image π) by omega) c.2)
  rwa [singleton_union,insert_erase m] at r

end Forests

end Representatives.Positions
