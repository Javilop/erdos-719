import ForestRank
import Tables
import Turns

/-! Link the original table semantics, which uses lists, to reductions of actual triple families. The original predicates take arguments of type `Type`. -/

noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

namespace Forests

variable {α : Type} [DecidableEq α] {F A B C : Family α} {t u q : Row α}

def incident (t q : Row α) := #q = 2 ∧ q ⊆ t

theorem share_pair : 2 ≤ #(t ∩ u) ↔ ∃ q, incident t q ∧ incident u q := by
  constructor
  · intro l
    obtain ⟨q,h,k⟩ := le_card_iff_exists_subset_card.mp l
    exact ⟨q,⟨k,h.trans inter_subset_left⟩,k,h.trans inter_subset_right⟩
  rintro ⟨q,⟨k,a⟩,_,b⟩
  exact k ▸ (card_le_card (subset_inter a b))

theorem list_separated (p : SeparatedRows 2 A) :
    A.toList.Pairwise (ForestCovers.disjoint incident) := by
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp A.nodup_toList)
  intro t u a b n q h k
  exact (Nat.not_le_of_lt (p t (mem_toList.mp a) u (mem_toList.mp b) n))
    (share_pair.mpr ⟨q,h,k⟩)

theorem table_reduction (o : Sets 3 F)
    (h : ForestCovers.reduction incident (fun t => t ∈ F)) : Reduction 2 F := by
  obtain ⟨p,c,n,s,d,e,v⟩ := h
  have z : p.Nodup := by
    refine List.nodup_iff_pairwise_ne.mpr (d.imp_of_mem ?_)
    rintro t u i _ k rfl
    have l : 2 ≤ #(t ∩ t) := by rw [inter_self,o _ (s _ i)];decide
    obtain ⟨q,x,y⟩ := share_pair.mp l
    exact k q x y
  let _ : Std.Symm (@ForestCovers.disjoint (Row α) (Row α) incident) :=
    ⟨fun _ _ h q a b => h q b a⟩
  refine ⟨p.toFinset,fun _ m => s _ (List.mem_toFinset.mp m),?_,?_,
    c.toFinset.filter (fun q => #q = 2),fun _ m => (mem_filter.mp m).2,?_,?_⟩
  · apply card_pos.mp
    rw [List.toFinset_card_of_nodup z]
    exact List.length_pos_iff.mpr n
  · intro t a u b k
    apply Nat.lt_of_not_ge
    intro l
    obtain ⟨q,x,y⟩ := share_pair.mp l
    exact d.forall (List.mem_toFinset.mp a) (List.mem_toFinset.mp b) k q x y
  · rw [List.toFinset_card_of_nodup z]
    exact (card_filter_le _ _).trans ((List.toFinset_card_le c).trans e)
  intro t m w
  obtain ⟨u,i,l⟩ := w
  obtain ⟨q,x,y⟩ := share_pair.mp l
  obtain ⟨r,j,k⟩ := v u (List.mem_toFinset.mp i) t m q y x
  exact ⟨r,mem_filter.mpr ⟨List.mem_toFinset.mpr j,k.1⟩,k.2⟩

def Finished (F : Family α) :=
  ∃ (E H B Q M : Row α → Prop) (s : ℤ) (paid : List (Row α)),
    ForestCovers.bound incident E H B Q M s ∧
    (paid.length : ℤ) ≤ s ∧ (∀ l, Q l → l ∈ paid) ∧ (∃ t, H t) ∧
    (∀ t, H t → t ∈ F) ∧
    ∀ r, H r → ∀ u ∈ F, ¬ H u → ∀ l,
      incident r l → incident u l → E l ∨ (B l ∧ (M l → l ∈ paid))

omit [DecidableEq α] in
theorem Finished.extract (h : Finished F) :
    ForestCovers.reduction incident (fun t => t ∈ F) := by
  obtain ⟨_,_,_,_,_,_,_,b,c,a,e,s,k⟩ := h
  exact ForestCovers.finish b _ c a e s k

end Forests

end Representatives.Positions
