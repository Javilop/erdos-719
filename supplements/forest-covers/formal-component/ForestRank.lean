module

public import ForestSimplices

/-! The ordered hypothesis gives a partition into complete pieces with the claimed saving in every rank, subject to the same explicit triple principle. -/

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

theorem rank_complete (h : F ⊆ W.powersetCard n) (m : A ⊆ complete n W F)
    (l : t ∈ rankParts n F A) : t ⊆ W ∧ (#t = n ∨ #t = n + 1) ∧ t.powersetCard n ⊆ F := by
  rcases mem_union.mp l with a | b
  · obtain ⟨q,r,d⟩ := mem_complete.mp (m a)
    exact ⟨q,.inr r,d⟩
  have v := (mem_sdiff.mp b).1
  obtain ⟨q,r⟩ := mem_powersetCard.mp (h v)
  refine ⟨q,.inl r,?_⟩
  intro s j
  obtain ⟨x,y⟩ := mem_powersetCard.mp j
  rwa [eq_of_subset_of_card_le x (r.le.trans y.ge)]

theorem rank_partition (h : F ⊆ W.powersetCard n) (m : A ⊆ complete n W F)
    (p : SeparatedRows n A) : RankPartition n W F (rankParts n F A) := by
  refine ⟨fun _ l => rank_complete h m l,?_⟩
  intro q i
  have k := (mem_powersetCard.mp (h i)).2
  have v : ∀ t, t ∈ rankParts n F A ∧ q ⊆ t →
      (t ∈ A ∧ q ⊆ t) ∨ (t = q ∧ q ∉ A.biUnion (powersetCard n)) := by
    rintro t ⟨a,b⟩
    rcases mem_union.mp a with c | c
    · exact .inl ⟨c,b⟩
    obtain ⟨r,s⟩ := mem_sdiff.mp c
    have e := (eq_of_subset_of_card_le b ((mem_powersetCard.mp (h r)).2.le.trans k.ge))
    exact .inr ⟨e.symm,e.symm ▸ s⟩
  by_cases a : q ∈ A.biUnion (powersetCard n)
  · obtain ⟨t,l,b⟩ := mem_biUnion.mp a
    have z := (mem_powersetCard.mp b).1
    refine ⟨t,⟨mem_union_left _ l,z⟩,?_⟩
    intro u j
    obtain ⟨c,d⟩ := (v _ j).resolve_right (fun w => w.2 a)
    exact unique_complete p c l k d z
  exact ⟨q,⟨mem_union_right _ (mem_sdiff.mpr ⟨i,a⟩),Subset.refl _⟩,
    fun _ j => ((v _ j).resolve_left (fun w => a (mem_biUnion.mpr
      ⟨_,w.1,mem_powersetCard.mpr ⟨w.2,k⟩⟩))).1⟩

theorem deletion_rank (h : F ⊆ W.powersetCard n) (p : Joint n (complete n W F)) :
    #F ≤ extremal n W + n * rankPacking n (complete n W F) := by
  obtain ⟨A,a,r,C,d,k,b⟩ := p
  have q : #A ≤ rankPacking n (complete n W F) :=
    le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr a,r⟩)
  have f : complete n W (F \ C) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro t l
    obtain ⟨i,j,e⟩ := mem_complete.mp l
    obtain ⟨x,y,z⟩ := b t (mem_complete.mpr ⟨i,j,e.trans sdiff_subset⟩)
    exact (mem_sdiff.mp (e (mem_powersetCard.mpr ⟨z,d _ y⟩))).2 y
  have e : #(F \ C) ≤ extremal n W :=
    le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans sdiff_subset h),f⟩)
  have := card_sdiff_add_card_inter F C
  have := (card_le_card (show F ∩ C ⊆ C from inter_subset_right)).trans
    (k.trans (Nat.mul_le_mul_left n q))
  omega

theorem Joint.conclusion (h : F ⊆ W.powersetCard n) (p : Joint n (complete n W F)) :
    Concludes n W F := by
  obtain ⟨A,m,r,k⟩ := rank_attained n (complete n W F)
  have c := rank_cost h m r
  rw [k] at c
  have d := deletion_rank h p
  exact ⟨_,rank_partition h m r,c,by omega⟩

theorem ordered_decomposition (u : TriplePrinciple α) {weight : α → ℕ}
    (h : F ⊆ W.powersetCard (n + 2))
    (p : OrderedTest n (complete (n + 2) W F) weight) : Concludes (n + 2) W F :=
  Joint.conclusion h (ordered_bound u (fun _ i => (mem_complete.mp i).2.1) p)

end Forests

end Representatives.Positions
