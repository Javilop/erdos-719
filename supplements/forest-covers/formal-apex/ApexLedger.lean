module

public import ApexCounts

/-! The central payment list after releasing private labels, retaining all ordinary y-edges and paying any extra packed labels. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions.Forests.ApexProof
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F G D A B T J R Q M P E L U : Family α}
  {W X Y Z C H I K V S t u p q r s : Row α}
  {a b c d e f g h i j k l x y z v w a' b' c' x' y' : α} {m n : ℕ}

variable {σ : α → α}

abbrev regular (X : Row α) (a c : α) (J R : Family α) := clearRows X (selected a c J R)

abbrev external (X : Row α) (a c : α) (R : Family α) := clearRows X (retained a c R)

theorem Stage.official (s : Stage F a y c X Z H σ J R) :
    regular X a c J R ⊆ star F y := (clear_sub _ _).trans s.chosen

theorem Stage.no_contact (_s : Stage F a y c X Z H σ J R) :
    Disjoint (regular X a c J R) ((J ∪ R) \ regular X a c J R) := by
  apply disjoint_left.mpr
  intro t i m
  exact (mem_sdiff.mp m).2 i

theorem Stage.regular_sub (_s : Stage F a y c X Z H σ J R) :
    regular X a c J R ⊆ J ∪ R := (clear_sub _ _).trans (selected_sub _ _ _ _)

theorem Stage.main_or_extra (s : Stage F a y c X Z H σ J R) (i : t ∈ regular X a c J R) :
    t ∈ mainGraph (star F y) a c X ∨ t ∈ external X a c R := by
  obtain ⟨q,d⟩ := mem_clearRows.mp i
  rcases mem_union.mp q with m | m
  · have u := mem_induced.mp (s.extension.inside m)
    exact .inl (mem_induced.mpr ⟨u.1,fun _ k =>
      s.routes.ordinary_of (u.2 k) (fun n => disjoint_left.mp d n k)⟩)
  exact .inr (mem_clearRows.mpr ⟨m,d⟩)

theorem Stage.ledger (s : Stage F a y c X Z H σ J R)
    (v : Disjoint (mainGraph (star F y) a c X) D) :
    Desk (star F y) y X (regular X a c J R)
      (boundary a y c ∪ (external X a c R ∪ (reserve F a y c X \ D)))
      (2 + #(external X a c R ∪ (reserve F a y c X \ D))) := by
  have m : mainGraph (star F y) a c X ⊆ reserve F a y c X \ D := fun _ h =>
    mem_sdiff.mpr ⟨mem_union_left _ h,fun d => disjoint_left.mp v h d⟩
  have k : external X a c R ⊆ star F y :=
    ((clear_sub _ _).trans (retained_sub _ _ _)).trans s.extension.extra
  have paid := union_sets (edge_sets s.hub.link.size k)
    (edge_sets s.hub.forest.1 (show reserve F a y c X \ D ⊆ _ from sdiff_subset))
  refine ⟨s.official,s.matching.shrink (clear_sub _ _),clear_avoids _ _,
    s.hub.boundary_paid.join ⟨paid,le_rfl⟩,?_,?_⟩
  · intro t h
    rcases s.main_or_extra h with i | i
    · exact mem_union_right _ (mem_union_right _ (m i))
    exact mem_union_right _ (mem_union_left _ i)
  intro t i d
  by_cases q : a ∈ t
  · have l : ({y,a} : Row α) ∈ boundary a y c := flip_mem (mem_insert_self _ _)
    exact ⟨_,mem_union_left _ l,insert_subset_insert y (singleton_subset_iff.mpr q)⟩
  by_cases f : c ∈ t
  · have l : ({y,c} : Row α) ∈ boundary a y c := mem_insert_of_mem (mem_singleton_self _)
    exact ⟨_,mem_union_left _ l,insert_subset_insert y (singleton_subset_iff.mpr f)⟩
  exact hit_paid (mem_union_right _ (mem_union_right _
    (m (mem_main.mpr ⟨i,q,f,d⟩)))) y

end Representatives.Positions.Forests.ApexProof
