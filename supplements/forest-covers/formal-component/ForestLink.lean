module

public import ForestReduction

/-! The triple principle is stated explicitly. Links use actual row differences and all rows containing the prefix. -/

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

def Apex (A : Family α) :=
  ∃ a : α, ∃ D : Family α, Forest D ∧ (∀ t ∈ D, a ∉ t) ∧
    ∀ t ∈ A, a ∉ t → Hits D t

def TriplePrinciple (α : Type*) [DecidableEq α] :=
  ∀ A : Family α, Sets 3 A → A.Nonempty → Apex A → Reduction 2 A

def link (F : Family α) (H : Row α) := (F.filter fun t => H ⊆ t).image fun t => t \ H

theorem mem_link : t ∈ link F H ↔ ∃ u ∈ F, H ⊆ u ∧ u \ H = t := by
  simp only [link,mem_image,mem_filter,and_assoc]

theorem link_row (a : t ∈ F) (b : H ⊆ t) : t \ H ∈ link F H :=
  mem_link.mpr ⟨_,a,b,rfl⟩

theorem link_mono (a : A ⊆ F) : link A H ⊆ link F H := by
  intro t m
  obtain ⟨u,i,b,rfl⟩ := mem_link.mp m
  exact link_row (a i) b

theorem link_nonempty (m : t ∈ F) (l : H ⊆ t) : (link F H).Nonempty :=
  ⟨_,link_row m l⟩

theorem Sets.link_three (o : Sets (#H + 3) F) : Sets 3 (link F H) := by
  intro t m
  obtain ⟨u,a,b,rfl⟩ := mem_link.mp m
  rw [card_sdiff_of_subset b,o _ a]
  omega

theorem restore_link (a : t ∈ link F H) : H ∪ t ∈ F ∧ Disjoint H t := by
  obtain ⟨u,m,b,rfl⟩ := mem_link.mp a
  exact ⟨by rwa [union_sdiff_of_subset b],disjoint_left.mpr fun _ l q => (mem_sdiff.mp q).2 l⟩

theorem disjoint_restore (a : Disjoint H t) : (H ∪ t) \ H = t := by
  ext x
  rw [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_left.mp a.symm h⟩⟩

theorem lift_card (a : A ⊆ link F H) : #(A.image fun t => H ∪ t) = #A := by
  apply card_image_of_injOn
  intro t m u l e
  change H ∪ t = H ∪ u at e
  have q := disjoint_restore (restore_link (a m)).2
  rw [←q,e,disjoint_restore (restore_link (a l)).2]

theorem lift_packing (p : SeparatedRows 2 A) :
    SeparatedRows (#H + 2) (A.image fun t => H ∪ t) := by
  intro t a u b q
  obtain ⟨t,c,rfl⟩ := mem_image.mp a
  obtain ⟨u,d,rfl⟩ := mem_image.mp b
  have k := p _ c _ d (fun e => q (congrArg (fun y => H ∪ y) e))
  have g : (H ∪ t) ∩ (H ∪ u) ⊆ H ∪ (t ∩ u) := by
    intro x h
    simp only [mem_inter,mem_union] at h ⊢
    tauto
  exact ((card_le_card g).trans (card_union_le _ _)).trans_lt (Nat.add_lt_add_left k _)

end Forests

end Representatives.Positions
