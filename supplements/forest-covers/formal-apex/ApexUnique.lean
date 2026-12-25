module

public import ApexTags

/-! Two leaves never receive a common label. A mixed row is protected by the matching at y. -/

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

variable {σ : α → α} {G₀ : Family α} {P₀ : Row α}

theorem Stage.tag_unique (s : Stage F a y c X Z H σ J R) (u : x ∈ X) (v : z ∈ X)
    (d : x ≠ z) (l : #P₀ ≤ 1) (p : Tagged F a y X Z H σ (J ∪ R) P₀ x t)
    (q : Tagged F a y X Z H σ (J ∪ R) P₀ z t) : False := by
  rcases p with i | ⟨i,f,r⟩ | ⟨i,f,r⟩ <;> rcases q with j | ⟨j,g,w⟩ | ⟨j,g,w⟩
  · exact s.routes.edge_unique u v d l i j
  · exact (inside_iff.mp i.1).2.1 (w ▸ mem_insert_self _ _)
  · exact (inside_iff.mp i.1).2.2 (w ▸ mem_insert_self _ _)
  · exact (inside_iff.mp j.1).2.1 (r ▸ mem_insert_self _ _)
  · have := s.routes.point_unique u v d f g
    have := pair_ident.mp (r.symm.trans w)
    grind only
  · have := s.routes.claim_not_y f
    have := s.hub.places.1
    have := pair_ident.mp (r.symm.trans w)
    grind only
  · exact (inside_iff.mp j.1).2.2 (r ▸ mem_insert_self _ _)
  · have := s.routes.claim_not_y g
    have := s.hub.places.1
    have := pair_ident.mp (r.symm.trans w)
    grind only
  have b : i = j := by
    have := pair_ident.mp (r.symm.trans w)
    grind only
  subst j
  exact s.extension.matching.reject f d g

theorem Stage.mixed_free (s : Stage F a y c X Z H σ J R)
    (m : x ∈ X) (f : ({x,i} : Row α) ∈ J ∪ R) : i ∉ ground (regular X a c J R) := by
  intro l
  obtain ⟨t,j,k⟩ := mem_ground.mp l
  have e := s.extension.matching.equal (s.regular_sub j) f k
    (mem_insert_of_mem (mem_singleton_self _))
  exact disjoint_left.mp (mem_clearRows.mp j).2 m (e ▸ mem_insert_self _ _)

theorem Tagged.short (h : Short (star F x) a y i j k) (v : x ∉ Z) :
    Tagged F a y X Z H σ G₀ P₀ x {i,j} := .inl ⟨h.inner_edge,.inl v⟩

theorem Tagged.long (h : Long (star F x) a y i j k l w) :
    Tagged F a y X Z H σ G₀ P₀ x {i,j} :=
  .inl ⟨h.inner_edge,.inr (.inl ⟨_,_,_,_,_,h,rfl⟩)⟩

theorem Tagged.apex (h : Begins (star F x) a y i) :
    Tagged F a y X Z H σ G₀ P₀ x {a,i} := .inr (.inl ⟨_,.inl h,rfl⟩)

theorem Tagged.hidden (u : x ∈ H) : Tagged F a y X Z H σ G₀ P₀ x {a,σ x} :=
  .inr (.inl ⟨_,.inr ⟨u,rfl⟩,rfl⟩)

theorem Tagged.mixed (m : ({x,i} : Row α) ∈ G₀) :
    Tagged F a y X Z H σ G₀ P₀ x {y,i} := .inr (.inr ⟨_,m,rfl⟩)

end Representatives.Positions.Forests.ApexProof
