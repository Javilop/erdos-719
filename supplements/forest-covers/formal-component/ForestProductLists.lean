module

public import ForestMaximal

/-! For a product, index the single lists and the three-point cores separately. An arbitrary projection constant on each endpoint pair suffices. -/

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

def form : Row α ⊕ Part α → Row α := Sum.elim id Prod.fst

def endPairs (P : Parts α) := P.image Prod.snd

def Projected (A : Family α) (P : Parts α) (ρ : α → γ) :=
  ∀ B ⊆ A, ∀ I ⊆ P, B.Nonempty ∨ I.Nonempty →
    2 * #B + #I < #((ground B ∪ I.biUnion Prod.fst).image ρ)

theorem form_values (A : Family α) (P : Parts α) (ρ : α → γ) :
    values form ρ (A.disjSum P) = (ground A ∪ P.biUnion Prod.fst).image ρ := by
  ext y
  constructor
  · intro l
    obtain ⟨i,m,x,a,rfl⟩ := mem_values.mp l
    apply mem_image_of_mem
    rcases mem_disjSum.mp m with ⟨_,b,rfl⟩ | ⟨_,b,rfl⟩
    · exact mem_union_left _ (mem_ground.mpr ⟨_,b,a⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,b,a⟩)
  intro h
  obtain ⟨x,b,rfl⟩ := mem_image.mp h
  rcases mem_union.mp b with l | l
  · obtain ⟨t,m,k⟩ := mem_ground.mp l
    exact at_values (inl_mem_disjSum.mpr m) k
  obtain ⟨g,m,k⟩ := mem_biUnion.mp l
  exact at_values (inr_mem_disjSum.mpr m) k

theorem form_sizes (p : Groups F A P) : Counts form (A.disjSum P) := by
  intro i l
  rcases mem_disjSum.mp l with ⟨_,b,rfl⟩ | ⟨_,b,rfl⟩
  · exact .inr (p.four b)
  exact .inl (p.pair _ b).core

theorem form_need (p : Groups F A P) (a : B ⊆ A) (b : I ⊆ P) :
    (∑ i ∈ B.disjSum I, demand (form i)) = 2 * #B + #I := by
  rw [sum_disjSum,sum_const_nat (fun i l =>
    show demand (form (.inl i)) = 2 from ite_eq_left (p.four (a l))),
    sum_const_nat (fun i l =>
    show demand (form (.inr i)) = 1 from ite_eq_right
      (show #i.1 ≠ 4 by rw [(p.pair _ (b l)).core];decide)),Nat.mul_one,Nat.mul_comm]

theorem projected_spacious (p : Groups F A P) (h : Projected A P ρ) :
    Spacious form ρ (A.disjSum P) := by
  intro Y m q
  obtain ⟨a,b⟩ := subset_disjSum.mp m
  have v : Y.toLeft.Nonempty ∨ Y.toRight.Nonempty := by
    obtain ⟨i,r⟩ := q
    cases i with
    | inl t => exact .inl ⟨t,by simpa using r⟩
    | inr j => exact .inr ⟨j,by simpa using r⟩
  rw [←toLeft_disjSum_toRight (u := Y),form_need p a b,form_values]
  exact h _ a _ b v

theorem Projected.marks (h : Projected A P ρ) : ∃ f, Marks A f := by
  apply disjoint_iff.mpr
  intro B b
  by_cases a : B.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp a,card_empty,Nat.mul_zero]
    exact Nat.zero_le _
  have s := h _ b ∅ (empty_subset _) (.inl a)
  simp at s
  exact s.le.trans card_image_le

end Forests

end Representatives.Positions
