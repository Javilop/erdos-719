module

public import ApexMiddle

/-! Data for the counting argument. The forest is exactly the union of the ordinary edges and the path edges. -/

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


abbrev star (F : Family α) (x : α) := link F {x}

def ordinary (G : Family α) (a c : α) (X : Row α) :=
  ground G \ insert a (insert c X)

def mainGraph (G : Family α) (a c : α) (X : Row α) :=
  induced G (ordinary G a c X)

def paths (F : Family α) (a y : α) (X : Row α) :=
  X.biUnion (fun x => inside (star F x) a y)

def reserve (F : Family α) (a y c : α) (X : Row α) :=
  mainGraph (star F y) a c X ∪ paths F a y X

structure Hub (F : Family α) (a y c : α) (X : Row α) : Prop where
  hard : Hard F
  active : y ∈ ground F
  places : a ≠ y ∧ a ≠ c ∧ y ≠ c
  some : X.Nonempty
  avoid : ∀ x ∈ X, x ≠ a ∧ x ≠ y ∧ x ≠ c
  apart : ∀ x ∈ X, ∀ z ∈ X, z ∉ ground (star F x)
  shapes : ∀ x ∈ X, HasPath (star F x) a y
  forest : Forest (reserve F a y c X)

theorem mem_ordinary : z ∈ ordinary G a c X ↔
    z ∈ ground G ∧ z ≠ a ∧ z ≠ c ∧ z ∉ X := by
  simp only [ordinary,mem_sdiff,mem_insert,not_or]

theorem mem_main : t ∈ mainGraph G a c X ↔ t ∈ G ∧ a ∉ t ∧ c ∉ t ∧ Disjoint X t := by
  constructor
  · intro l
    obtain ⟨i,j⟩ := mem_induced.mp l
    exact ⟨i,fun m => (mem_ordinary.mp (j m)).2.1 rfl,
      fun m => (mem_ordinary.mp (j m)).2.2.1 rfl,
      disjoint_left.mpr (fun _ m n => (mem_ordinary.mp (j n)).2.2.2 m)⟩
  rintro ⟨i,j,k,d⟩
  exact mem_induced.mpr ⟨i,fun z m => mem_ordinary.mpr ⟨in_ground i m,
    fun e => j (e ▸ m),fun e => k (e ▸ m),fun n => disjoint_left.mp d n m⟩⟩

theorem Seed.main (p : Seed F a D) (e : Tip (induced D (branches D)) y c) :
    mainGraph (star F y) a c (twigs D y) ⊆ D := by
  intro t k
  obtain ⟨i,j,l,f⟩ := mem_main.mp k
  have v : a ≠ y := fun m => p.apart (m ▸ (mem_branches.mp e.core.1).1)
  obtain ⟨u,h,s⟩ := p.contains _ (mem_point_link.mp i).2
    (fun z => (mem_insert.mp z).elim v j)
  have no : y ∉ u := by
    intro m
    obtain ⟨z,g,rfl⟩ := in_edge p.forest.1 h m
    have r : z ∈ t := (mem_insert.mp (s (mem_insert_of_mem (mem_singleton_self _)))).resolve_left
      g.1.symm
    rcases e.classify g with w | w
    · exact l (w ▸ r)
    exact disjoint_left.mp f w r
  have b : u ⊆ t := fun _ m => (mem_insert.mp (s m)).resolve_left (fun w => no (w ▸ m))
  exact eq_of_subset_of_card_le b (by rw [p.forest.1 _ h,point_link_sets p.hard.size y _ i]) ▸ h

theorem Seed.hub (p : Seed F a D) : ∃ y c X, Hub F a y c X := by
  obtain ⟨y,c,e⟩ := tip_of_forest (p.forest.shrink (induced_sub _ _)) p.pruned
  have v := mem_branches.mp e.core.1
  have w := mem_branches.mp e.core.2
  refine ⟨y,c,twigs D y,p.hard,p.active v.1,
    ⟨fun m => p.apart (m ▸ v.1),fun m => p.apart (m ▸ w.1),e.edge.1⟩,
    e.twigs_some,?_,?_,?_,p.forest.shrink (union_subset (p.main e) ?_)⟩
  · intro x m
    have h := mem_twigs.mp m
    exact ⟨h.out p,h.edge.1,fun k => w.2 ⟨y,k ▸ h⟩⟩
  · intro x m z n
    exact p.no_tip (mem_twigs.mp m) (mem_twigs.mp n) (mem_twigs.mp n).edge.1
  · intro x m
    rcases p.forms (mem_twigs.mp m) with ⟨_,_,_,h⟩ | ⟨_,_,_,_,_,h⟩ <;> exact ⟨_,h.begins⟩
  intro t k
  obtain ⟨x,m,n⟩ := mem_biUnion.mp k
  have v := mem_twigs.mp m
  exact p.residual (v.out p) v.edge.1 (v.forces p.forest) n

end Representatives.Positions.Forests.ApexProof
