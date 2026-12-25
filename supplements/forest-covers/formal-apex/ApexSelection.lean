module

public import ApexMargin

/-! Matching choices with one point forbidden. The central part remains a matching after omitting selected outside edges. -/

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


theorem Hub.extend (h : Hub F a y c X) (n : z ∉ ordinary (star F y) a c X) :
    ∃ J R, Extension (star F y) (ordinary (star F y) a c X) J R ∧
      z ∉ ground (J ∪ R) :=
  complete_matching h.link.expands sdiff_subset h.ordinary_forest n

theorem ordinary_first (G : Family α) (a c : α) (X : Row α) :
    a ∉ ordinary G a c X := fun m => (mem_ordinary.mp m).2.1 rfl

theorem ordinary_next (G : Family α) (a c : α) (X : Row α) :
    c ∉ ordinary G a c X := fun m => (mem_ordinary.mp m).2.2.1 rfl

theorem ordinary_missing (G : Family α) (a c : α) (m : x ∈ X) :
    x ∉ ordinary G a c X := fun i => (mem_ordinary.mp i).2.2.2 m

theorem Extension.main_away (p : Extension G V J R) (n : z ∉ V) :
    z ∉ ground J := away_mono (fun i => n (induced_ground G V i)) p.inside

theorem Extension.outer (p : Extension G V J R) : Disjoint (induced G V) R := by
  apply disjoint_left.mpr
  intro t i m
  obtain ⟨_,_,_,n,rfl⟩ := p.across _ m
  exact n ((mem_induced.mp i).2 (mem_insert_of_mem (mem_singleton_self _)))

theorem Extension.no_outside_pair (p : Extension G V J R) (n : x ∉ V) (m : z ∉ V) :
    ({x,z} : Row α) ∉ J ∪ R := by
  intro k
  rcases mem_union.mp k with i | i
  · exact p.main_away n (in_ground i (mem_insert_self _ _))
  obtain ⟨u,j,v,_,f⟩ := p.across _ i
  rcases pair_ident.mp f with ⟨rfl,_⟩ | ⟨_,rfl⟩
  · exact n j
  exact m j

theorem Extension.central (p : Extension G (ordinary G a c X) J R)
    (u : L ⊆ R) (k : Disjoint X (ground L)) : Central G a c X J L := by
  refine ⟨p.inside,u.trans p.extra,p.outer.mono_right u,?_,
    p.matching.shrink (union_subset subset_union_left (u.trans subset_union_right))⟩
  rw [ground_merge]
  exact disjoint_union_right.mpr ⟨disjoint_left.mpr
    (fun _ m => p.main_away (ordinary_missing _ _ _ m)),k⟩

theorem Extension.single (p : Extension G (ordinary G a c {x}) J R)
    (k : x ∉ ground (J ∪ R)) : Central G a c {x} J R :=
  p.central (Subset.refl _) (disjoint_singleton_left.mpr (away_mono k subset_union_right))

theorem Matching.drop (p : Matching J) (m : t ∈ J) (i : x ∈ t) : x ∉ ground (J.erase t) := by
  intro u
  obtain ⟨v,j,k⟩ := mem_ground.mp u
  obtain ⟨d,n⟩ := mem_erase.mp j
  exact d (p.equal n m k i)

theorem Matching.alternative (p : Matching J) (n : i ≠ k) :
    ({a,i} : Row α) ∉ J ∨ ({a,k} : Row α) ∉ J := by
  by_cases v : ({a,i} : Row α) ∈ J
  swap
  · exact .inl v
  refine .inr (fun w => ?_)
  have g := pair_ident.mp (p.equal v w (mem_insert_self _ _) (mem_insert_self _ _))
  grind only

theorem not_in_left (h : a ∉ ground J) : ({a,b} : Row α) ∉ J :=
  fun i => h (in_ground i (mem_insert_self _ _))

theorem not_in_right (h : b ∉ ground J) : ({a,b} : Row α) ∉ J :=
  fun i => h (in_ground i (mem_insert_of_mem (mem_singleton_self _)))

end Representatives.Positions.Forests.ApexProof
