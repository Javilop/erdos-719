module

public import ApexOrdinaryLong

/-! Only the matched representative can use the two released payments, by the short-interior crossing argument. -/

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

variable {σ : α → α} {P₀ : Row α} {δ : α → Entry α}

theorem Short.inner_count (h : Short G a y i j k) : #(inside G a y) = 2 := by
  have e : inside G a y = {{i,j},{j,k}} := by
    ext t
    rw [mem_insert,mem_singleton]
    exact ⟨h.inner,fun v => v.elim (fun f => f ▸ h.inner_edge)
      (fun f => f ▸ flip_mem h.reverse.inner_edge)⟩
  rw [e]
  apply card_pair_eq_two_iff.mpr
  intro l
  have := pair_ident.mp l
  have := h.ends
  have := h.ij.1
  grind only

theorem Short.absent_out (h : Short (star F x) a y i j k) (v : j ∉ ground (star F y)) :
    Disjoint (star F y) (inside (star F x) a y) := by
  apply disjoint_left.mpr
  intro t m n
  apply v
  apply in_ground m
  rcases h.inner n with rfl | rfl <;> simp

theorem Routes.release (r : Routes F a y c X Z H σ) (m : x ∈ H) :
    Returnable F a y c X x (inside (star F x) a y) := by
  obtain ⟨i,k,s⟩ := r.marked m
  have n := (r.absent _ m).1
  refine ⟨Subset.refl _,(s.absent_out n).mono_left (induced_sub _ _),?_⟩
  intro z l d
  apply disjoint_left.mpr
  intro t u w
  have f := r.hub.apart _ (r.sub m) _ l
  rcases s.inner w with rfl | rfl
  · exact r.hub.hard.private_edge f d.symm s (r.hub.shapes _ l) n u
  exact r.hub.hard.private_edge f d.symm s.reverse (r.hub.shapes _ l) n (flip_mem u)

theorem Stage.external_sub (s : Stage F a y c X Z H σ J R) :
    external X a c R ⊆ star F y :=
  ((clear_sub _ _).trans (retained_sub _ _ _)).trans s.extension.extra

theorem Stage.award (s : Stage F a y c X Z H σ J R)
    (u : x ∈ usedAt X (selected a c J R)) :
    ∃ i k, Short (star F x) a y i (σ x) k ∧
      (({x,i} : Row α) ∈ selected a c J R ∨ ({x,a} : Row α) ∈ selected a c J R) := by
  have l := s.represented u
  obtain ⟨i,k,r⟩ := s.routes.marked l
  obtain ⟨t,m,n⟩ := mem_ground.mp (mem_inter.mp u).2
  obtain ⟨z,f,_⟩ := in_edge (edge_sets s.hub.link.size s.chosen) m n
  have g : Adj (star F y) x z := ⟨f.1,s.chosen f.2⟩
  have h := g.shift s.hub.hard.size
  rcases r.points h.right with v | v | v | v | v
  · subst z;exact ⟨_,_,r,.inr f.2⟩
  · exact False.elim (h.1.symm v)
  · subst z;exact ⟨_,_,r,.inl f.2⟩
  · exact False.elim ((s.routes.absent _ l).1 (v ▸ g.right))
  subst z;exact ⟨_,_,r.reverse,.inl f.2⟩

theorem Stage.apex_credit (s : Stage F a y c X Z H σ J R)
    (u : x ∈ X) (v : ({x,a} : Row α) ∈ selected a c J R) : extraCredit X a c R x = 1 := by
  have q := (mem_union.mp v).resolve_left (not_in_right (s.extension.main_away s.routes.exceptional.1))
  exact unit_yes (mem_inter.mpr ⟨u,in_ground q (mem_insert_self _ _)⟩)

end Representatives.Positions.Forests.ApexProof
