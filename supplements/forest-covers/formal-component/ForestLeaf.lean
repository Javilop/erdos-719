module

public import ForestStep
public import ForestProduct

/-! At a forest leaf, triples of the link avoiding its parent must still contain an edge of the forest after the parent is deleted. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R D E : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

namespace Forests

theorem Forest.shrink (p : Forest D) (h : E ⊆ D) : Forest E :=
  ⟨fun _ a => p.1 _ (h a),p.2.shrink h⟩

theorem Forest.leaf (p : Forest D) (h : D.Nonempty) :
    ∃ x ∈ ground D, ∃ a : α, a ≠ x ∧ ∀ t ∈ D, x ∈ t → a ∈ t := by
  have b : ∃ x ∈ ground D, #(uses D x) = 1 := by
    by_contra ng
    have q : ∀ x ∈ ground D, 2 ≤ #(uses D x) := by
      intro x m
      have c := used m
      have k := show #(uses D x) ≠ 1 from fun e => ng ⟨_,m,e⟩
      omega
    have f := sum_le_sum q
    rw [count_by_rows D (ground D),sum_const,sum_const_nat
      (fun t m => show #(t ∩ ground D) = 2 by rw [inter_eq_left.mpr (in_ground m),p.1 _ m])] at f
    change #(ground D) * 2 ≤ #D * 2 at f
    have d := p.2 _ (Subset.refl _) h
    rw [values_id] at d
    omega
  obtain ⟨x,m,e⟩ := b
  obtain ⟨t,a,k⟩ := mem_ground.mp m
  obtain ⟨y,l,n⟩ := exists_mem_ne (by rw [p.1 _ a];decide : 1 < #t) x
  refine ⟨x,m,y,n,?_⟩
  intro u c v
  have q := card_le_one.mp e.le _ (mem_uses.mpr ⟨c,v⟩) _ (mem_uses.mpr ⟨a,k⟩)
  exact q.symm ▸ l

theorem InForest.shrink (h : InForest F D) (a : B ⊆ F) : InForest B D :=
  ⟨h.1,fun _ m => h.2 _ (a m)⟩

theorem InForest.active (h : InForest F D) (a : F.Nonempty) :
    ∃ E, InForest F E ∧ E.Nonempty ∧ ground E ⊆ ground F := by
  let E := D.filter (fun t => t ⊆ ground F)
  refine ⟨E,⟨h.1.shrink (filter_subset _ _),?_⟩,?_,?_⟩
  · intro t m
    obtain ⟨u,i,k⟩ := h.2 _ m
    exact ⟨u,mem_filter.mpr ⟨i,k.trans (in_ground m)⟩,k⟩
  · obtain ⟨_,m⟩ := a
    obtain ⟨u,i,k⟩ := h.2 _ m
    exact ⟨u,mem_filter.mpr ⟨i,k.trans (in_ground m)⟩⟩
  intro x m
  obtain ⟨_,i,k⟩ := mem_ground.mp m
  exact (mem_filter.mp i).2 k

theorem InForest.prefix (h : InForest F D) : PrefixLinks 1 F := by
  intro B b m
  obtain ⟨E,v,e,k⟩ := (h.shrink b).active m
  obtain ⟨x,a,y,n,w⟩ := v.1.leaf e
  obtain ⟨_,l,i⟩ := mem_ground.mp (k a)
  refine ⟨{x},card_singleton x,link_nonempty l (singleton_subset_iff.mpr i),
    y,E.filter (fun t => y ∉ t),v.1.shrink (filter_subset _ _),fun _ r => (mem_filter.mp r).2,?_⟩
  rintro t q g
  obtain ⟨u,f,j,rfl⟩ := mem_link.mp q
  have s : y ∉ u := fun z => g (mem_sdiff.mpr ⟨z,fun c => n (mem_singleton.mp c)⟩)
  obtain ⟨t,r,d⟩ := v.2 _ f
  refine ⟨t,mem_filter.mpr ⟨r,fun z => s (d z)⟩,?_⟩
  intro z c
  exact mem_sdiff.mpr ⟨d c,fun p => s (d (w _ r ((mem_singleton.mp p) ▸ c)))⟩

end Forests

end Representatives.Positions
