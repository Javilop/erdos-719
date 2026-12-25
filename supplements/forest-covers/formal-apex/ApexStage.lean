module

public import ApexExtended

/-! Retain the internal matching and the outside matches to a or c. Each discarded edge uses an unmarked leaf. -/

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

def retained (a c : α) (R : Family α) := R.filter (fun t => a ∈ t ∨ c ∈ t)

def selected (a c : α) (J R : Family α) := J ∪ retained a c R

def clearRows (X : Row α) (A : Family α) := A.filter (Disjoint X)

def usedAt (X : Row α) (A : Family α) := X ∩ ground A

structure Stage (F : Family α) (a y c : α) (X Z H : Row α) (σ : α → α)
    (J R : Family α) : Prop where
  routes : Routes F a y c X Z H σ
  extension : Extension (star F y) (extended (star F y) a c X H) J R

theorem mem_retained : t ∈ retained a c R ↔ t ∈ R ∧ (a ∈ t ∨ c ∈ t) := mem_filter

theorem retained_sub (a c : α) (R : Family α) : retained a c R ⊆ R := filter_subset _ _

theorem selected_sub (a c : α) (J R : Family α) : selected a c J R ⊆ J ∪ R :=
  union_subset subset_union_left ((retained_sub _ _ _).trans subset_union_right)

theorem mem_clearRows : t ∈ clearRows X A ↔ t ∈ A ∧ Disjoint X t := mem_filter

theorem clear_sub (X : Row α) (A : Family α) : clearRows X A ⊆ A := filter_subset _ _

theorem clear_avoids (X : Row α) (A : Family α) : Disjoint X (ground (clearRows X A)) := by
  apply disjoint_left.mpr
  intro x i m
  obtain ⟨_,u,v⟩ := mem_ground.mp m
  exact disjoint_left.mp (mem_clearRows.mp u).2 i v

theorem Stage.hub (s : Stage F a y c X Z H σ J R) : Hub F a y c X := s.routes.hub

theorem Stage.chosen (s : Stage F a y c X Z H σ J R) :
    selected a c J R ⊆ star F y :=
  (selected_sub _ _ _ _).trans s.extension.both

theorem Stage.matching (s : Stage F a y c X Z H σ J R) :
    Matching (selected a c J R) :=
  s.extension.matching.shrink (selected_sub _ _ _ _)

theorem Stage.selected_size (s : Stage F a y c X Z H σ J R) :
    #(selected a c J R) = #J + #(retained a c R) :=
  card_union_of_disjoint (s.extension.apart.mono_right (retained_sub _ _ _))

theorem Stage.represented (s : Stage F a y c X Z H σ J R) :
    usedAt X (selected a c J R) ⊆ H := by
  intro x u
  obtain ⟨m,n⟩ := mem_inter.mp u
  obtain ⟨t,i,j⟩ := mem_ground.mp n
  have g : x ∈ extended (star F y) a c X H := by
    rcases mem_union.mp i with v | v
    · exact (mem_induced.mp (s.extension.inside v)).2 j
    obtain ⟨k,d⟩ := mem_retained.mp v
    obtain ⟨z,l,w,f,rfl⟩ := s.extension.across _ k
    rcases mem_insert.mp j with rfl | q
    · exact l
    have := mem_singleton.mp q
    have a₀ : a ≠ z := fun e => s.routes.exceptional.1 (e ▸ l)
    have c₀ : c ≠ z := fun e => s.routes.exceptional.2 (e ▸ l)
    have z₀ := s.hub.avoid x m
    simp only [mem_insert,mem_singleton] at d
    grind only
  exact (mem_union.mp g).resolve_left (ordinary_missing _ _ _ m)

theorem Stage.discarded (s : Stage F a y c X Z H σ J R)
    (i : t ∈ R \ retained a c R) :
    ∃ x ∈ X \ H, x ∈ t ∧ x ∈ ground (J ∪ R) := by
  obtain ⟨j,k⟩ := mem_sdiff.mp i
  obtain ⟨u,_,v,f,rfl⟩ := s.extension.across _ j
  have d : v ∈ ({u,v} : Row α) := mem_insert_of_mem (mem_singleton_self _)
  have l : v ∈ X := by
    rcases mem_union.mp (ground_split (star F y) a c X (in_ground (s.extension.extra j) d))
        with m | m
    · exact False.elim (f (mem_union_left _ m))
    rcases mem_insert.mp m with rfl | q
    · exact False.elim (k (mem_retained.mpr ⟨j,.inl d⟩))
    rcases mem_insert.mp q with rfl | q
    · exact False.elim (k (mem_retained.mpr ⟨j,.inr d⟩))
    exact q
  exact ⟨v,mem_sdiff.mpr ⟨l,fun m => f (mem_union_right _ m)⟩,d,in_ground (mem_union_right J j) d⟩

end Representatives.Positions.Forests.ApexProof
