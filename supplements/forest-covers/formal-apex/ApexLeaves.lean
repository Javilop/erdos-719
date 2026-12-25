module

public import ApexLongs

/-! Section 6 of the original paper. Trim the given forest to active points and read off the two leaf profiles. -/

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


structure Seed (F : Family α) (a : α) (D : Family α) : Prop where
  hard : Hard F
  forest : Forest D
  active : ground D ⊆ ground F
  apart : a ∉ ground D
  contains : ∀ t ∈ F, a ∉ t → Hits D t

structure Tip (D : Family α) (x b : α) : Prop where
  edge : Adj D x b
  only : ∀ z, Adj D x z → z = b

theorem Hard.seed (p : Hard F) (e : Apex F) : ∃ a D, Seed F a D := by
  obtain ⟨a,E,k,i,j⟩ := e
  refine ⟨a,induced E (ground F),p,k.shrink (induced_sub _ _),induced_ground _ _,?_,?_⟩
  · intro l
    obtain ⟨_,m,n⟩ := mem_ground.mp l
    exact i _ ((induced_sub _ _) m) n
  intro t m n
  obtain ⟨u,h,s⟩ := j _ m n
  exact ⟨_,mem_induced.mpr ⟨h,s.trans (in_ground m)⟩,s⟩

theorem tip_of_forest (d : Forest D) (n : D.Nonempty) : ∃ x b, Tip D x b := by
  obtain ⟨x,g,b,f,c⟩ := d.leaf n
  have v : ∀ z, Adj D x z → z = b := by
    intro z h
    exact (mem_singleton.mp ((mem_insert.mp (c _ h.2 (mem_insert_self _ _))).resolve_left f)).symm
  obtain ⟨_,m,l⟩ := mem_ground.mp g
  obtain ⟨_,p,_⟩ := in_edge d.1 m l
  exact ⟨x,b,(v _ p) ▸ p,v⟩

theorem Tip.forces (p : Tip D x b) (d : Forest D) :
    ∀ t ∈ D, x ∈ t → b ∈ t := by
  intro t m n
  obtain ⟨z,e,rfl⟩ := in_edge d.1 m n
  exact mem_insert_of_mem (mem_singleton.mpr (p.only _ e).symm)

theorem Seed.residual (p : Seed F a D) (n : x ≠ a) (f : x ≠ b)
    (q : ∀ t ∈ D, x ∈ t → b ∈ t) :
    induced (link F {x}) (rest (link F {x}) a b) ⊆ D := by
  intro t i
  obtain ⟨m,l⟩ := mem_induced.mp i
  have ma : a ∉ t := fun k => (mem_sdiff.mp (l k)).2 (mem_insert_self _ _)
  have mb : b ∉ t := fun k => (mem_sdiff.mp (l k)).2 (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨u,h,s⟩ := p.contains _ (mem_point_link.mp m).2
    (fun e => (mem_insert.mp e).elim n.symm ma)
  have xub : x ∉ u := fun z => (mem_insert.mp (s (q _ h z))).elim f.symm mb
  have v : u ⊆ t := fun z f => (mem_insert.mp (s f)).resolve_left fun e => xub (e ▸ f)
  have e := eq_of_subset_of_card_le v (by rw [p.forest.1 _ h,point_link_sets p.hard.size x _ m])
  exact e ▸ h

theorem Seed.nonempty (p : Seed F a D) : D.Nonempty := by
  by_contra v
  obtain ⟨t,i⟩ := p.hard.some
  obtain ⟨x,j,k⟩ := exists_mem_ne (by rw [p.hard.size _ i];decide : 1 < #t) a
  have f := p.residual (b := a) k k (fun _ m => False.elim (v ⟨_,m⟩))
  obtain ⟨_,_,u⟩ := (p.hard.point (in_ground i j)).path (p.forest.shrink f)
  exact u.diff rfl

theorem Seed.forms (p : Seed F a D) (e : Tip D x b) :
    (∃ i j k, Short (link F {x}) a b i j k) ∨ ∃ i j k l w, Long (link F {x}) a b i j k l w := by
  have n : x ≠ a := fun g => p.apart (g ▸ e.edge.left)
  exact (p.hard.point (p.active e.edge.left)).forms
    (p.forest.shrink (p.residual n e.edge.1 (e.forces p.forest)))

end Representatives.Positions.Forests.ApexProof
