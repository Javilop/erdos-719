module

public import ForestPurchases

/-! Lift a nonempty triple reduction through a prefix of any size. The proof follows the link argument credited to Davis and contributors in Section 18. -/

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

theorem inside_neighbour (w : #H + 2 ≤ #(u ∩ (H ∪ t))) :
    2 ≤ #((u \ H) ∩ t) := by
  have v : u ∩ (H ∪ t) ⊆ H ∪ ((u \ H) ∩ t) := by
    intro x m
    obtain ⟨a,b⟩ := mem_inter.mp m
    by_cases c : x ∈ H
    · exact mem_union_left _ c
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨a,c⟩,(mem_union.mp b).resolve_left c⟩)
  have := w.trans ((card_le_card v).trans (card_union_le _ _))
  omega

theorem lift_reduction (o : Sets (#H + 3) F) (p : Reduction 2 (link F H)) :
    Reduction (#H + 2) F := by
  obtain ⟨A,a,b,r,B,d,k,l⟩ := p
  refine ⟨A.image fun t => H ∪ t,?_,b.image _,lift_packing r,lifted H A B,lifted_size o a d,
    by rw [lift_card a];exact lifted_cost H k,?_⟩
  · intro t h
    obtain ⟨_,m,rfl⟩ := mem_image.mp h
    exact (restore_link (a m)).1
  rintro u i ⟨_,m,q⟩
  obtain ⟨t,g,rfl⟩ := mem_image.mp m
  by_cases s : H ⊆ u
  · exact lifted_inside s (l _ (link_row i s) ⟨t,g,inside_neighbour q⟩)
  exact lifted_outside (o _ (restore_link (a g)).1) g s q

theorem Apex.shrink (h : Apex F) (m : A ⊆ F) : Apex A := by
  obtain ⟨x,D,p,a,d⟩ := h
  exact ⟨x,D,p,a,fun _ l => d _ (m l)⟩

theorem apex_bound (u : TriplePrinciple α) (o : Sets 3 F) (h : Apex F) : Joint 2 F :=
  reductions_suffice o (fun _ m a => u _ (fun _ i => o _ (m i)) a (h.shrink m))

def PrefixLinks (n : ℕ) (F : Family α) :=
  ∀ B ⊆ F, B.Nonempty → ∃ H, #H = n ∧ (link B H).Nonempty ∧ Apex (link B H)

theorem prefix_bound (u : TriplePrinciple α) (o : Sets (n + 3) F)
    (h : PrefixLinks n F) : Joint (n + 2) F := by
  apply reductions_suffice o
  intro B m a
  obtain ⟨H,d,e,p⟩ := h _ m a
  subst n
  have k : Sets (#H + 3) B := fun _ i => o _ (m i)
  exact lift_reduction k (u _ k.link_three e p)

end Forests

end Representatives.Positions
