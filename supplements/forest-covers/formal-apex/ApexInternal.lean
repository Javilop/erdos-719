module

public import ApexTerminal

/-! Interfaces for the common-endpoint and long-terminal exclusions using the actual induced graph. -/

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


def inside (G : Family α) (a b : α) := induced G (rest G a b)

theorem inside_iff : t ∈ inside G a b ↔ t ∈ G ∧ a ∉ t ∧ b ∉ t := by
  constructor
  · intro l
    obtain ⟨m,n⟩ := mem_induced.mp l
    exact ⟨m,fun i => (mem_sdiff.mp (n i)).2 (mem_insert_self _ _),
      fun i => (mem_sdiff.mp (n i)).2 (mem_insert_of_mem (mem_singleton_self _))⟩
  rintro ⟨m,k,v⟩
  apply mem_induced.mpr
  refine ⟨m,fun z i => mem_sdiff.mpr ⟨in_ground m i,?_⟩⟩
  intro l
  rcases mem_insert.mp l with e | e
  · exact k (e ▸ i)
  exact v ((mem_singleton.mp e) ▸ i)

theorem Short.inner (h : Short G a b i j k) (v : t ∈ inside G a b) :
    t = {i,j} ∨ t = {j,k} := by
  obtain ⟨m,r,s⟩ := inside_iff.mp v
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at r s ⊢

theorem Long.inner (h : Long G a b i j k l w) (v : t ∈ inside G a b) :
    t = {i,j} ∨ t = {j,k} ∨ t = {k,l} ∨ t = {l,w} := by
  obtain ⟨m,r,s⟩ := inside_iff.mp v
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at r s ⊢

theorem Short.begins (h : Short G a b i j k) : Begins G a b i := .inl ⟨_,_,h⟩

theorem Long.begins (h : Long G a b i j k l w) : Begins G a b i := .inr ⟨_,_,_,_,h⟩

theorem Hard.end_short (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Long (link F {x}) a b i j k l w) (g : Short (link F {y}) a b c f v)
    (p : ({i,j} : Row α) = {c,f}) : False := by
  rcases pair_ident.mp p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact o.no_common e d h.begins g.begins
  exact o.end_tiny e d h g

theorem Hard.end_long (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Long (link F {x}) a b i j k l w) (g : Long (link F {y}) a b c f v z a')
    (p : ({i,j} : Row α) = {c,f}) : False := by
  rcases pair_ident.mp p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact o.no_common e d h.begins g.begins
  exact o.end_edge e d h g

theorem Hard.end_inner (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Long (link F {x}) a b i j k l w) (g : Long (link F {y}) a b c f v z a')
    (p : ({i,j} : Row α) = {f,v}) : False := by
  rcases pair_ident.mp p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact o.end_inside e d h g
  exact o.end_opposite e d h g

def HasPath (G : Family α) (a b : α) := ∃ i, Begins G a b i

theorem Hard.terminal (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Long (link F {x}) a b i j k l w) (q : HasPath (link F {y}) a b) :
    ({i,j} : Row α) ∉ inside (link F {y}) a b := by
  intro p
  obtain ⟨v,q⟩ := q
  rcases q with ⟨z,u,g⟩ | ⟨c,f,z,u,g⟩
  · rcases g.inner p with n | n
    · exact o.end_short e d h g n
    exact o.end_short e d h g.reverse (n.trans (pair_comm _ _))
  rcases g.inner p with n | n | n | n
  · exact o.end_long e d h g n
  · exact o.end_inner e d h g n
  · exact o.end_inner e d h g.reverse (n.trans (pair_comm _ _))
  exact o.end_long e d h g.reverse (n.trans (pair_comm _ _))

end Representatives.Positions.Forests.ApexProof
