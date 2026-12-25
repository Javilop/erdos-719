module

public import ThreeMarked
import all PrivateDirections

/-! Only incidences at two-sided A pairs with a required default need coordination. These incidences form a matching on the original positions. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Three
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 3 F M}

def Due (Y : Scene 3 F M) (A : Finset (Row α)) (u : Row α) :=
  Owed Y A u ∨ Mark Y A u

def InUse (Y : Scene 3 F M) (A : Finset (Row α)) (u : Row α) :=
  ∃ v, Work Y A u v

def Risk (Y : Scene 3 F M) (A : Finset (Row α)) (u : Row α) :=
  Due Y A u ∧ ∃ v, TypeA Y u v ∧ InUse Y A v

def HardEdge (Y : Scene 3 F M) (A : Finset (Row α)) (u v : Row α) :=
  Work Y A u v ∧ Risk Y A u ∧ Risk Y A v

def hardEdges (Y : Scene 3 F M) (A : Finset (Row α)) :=
  (singles 3 F M).powerset.filter fun E => ∃ u v, HardEdge Y A u v ∧ E = {u,v}

def team (Y : Scene 3 F M) (u : Row α) :=
  insert u ((singles 3 F M).filter (TypeA Y u))

def reserve (Y : Scene 3 F M) (E : Finset (Row α)) := E.image (team Y)

theorem due_iff (z : TypeA Y u v) : Due Y A u ↔ Due Y A v :=
  or_congr (owed_iff z) (mark_iff z)

theorem HardEdge.symm (z : HardEdge Y A u v) : HardEdge Y A v u :=
  ⟨z.1.turn,z.2.2,z.2.1⟩

theorem HardEdge.unique (z : HardEdge Y A u v) (y : HardEdge Y A u w) : v = w := by
  obtain ⟨h,p,r,j,i⟩ := z.2.1
  rcases h with g | g
  · exact unique_owed r g i.1.choose_spec z.1.1.choose_spec y.1.1.choose_spec
  exact unique_mark g z.1 y.1

theorem mem_hardEdges : I ∈ hardEdges Y A ↔ ∃ u v, HardEdge Y A u v ∧ I = {u,v} := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨u,v,x,rfl⟩ := h
  exact mem_powerset.mpr (insert_subset x.1.typeB.1.left
    (singleton_subset_iff.mpr x.1.typeB.1.right))

theorem ends (j : I ∈ hardEdges Y A) (a' : u ∈ I) : ∃ v, HardEdge Y A u v ∧ I = {u,v} := by
  obtain ⟨x,y,h,rfl⟩ := mem_hardEdges.mp j
  rcases mem_insert.mp a' with rfl | n
  · exact ⟨_,h,rfl⟩
  rw [mem_singleton.mp n]
  exact ⟨_,h.symm,pair_comm _ _⟩

theorem hard_disjoint (j : I ∈ hardEdges Y A) (i : J ∈ hardEdges Y A) (e : I ≠ J) :
    Disjoint I J := by
  apply disjoint_left.mpr
  intro u h g
  obtain ⟨v,x,m⟩ := ends j h
  obtain ⟨w,y,n⟩ := ends i g
  exact e (by rw [m,n,x.unique y])

theorem team_eq (z : TypeA Y u v) : team Y u = {u,v} := by
  have g : (singles 3 F M).filter (TypeA Y u) = {v} := by
    ext x
    exact ⟨fun h => mem_singleton.mpr (matchA (mem_filter.mp h).2 z),fun h => by
      rw [mem_singleton.mp h];exact mem_filter.mpr ⟨z.1.right,z⟩⟩
  rw [team,g]

theorem team_same (z : TypeA Y u v) : team Y u = team Y v := by
  rw [team_eq z,team_eq z.symm,pair_comm]

theorem team_in (Y : Scene 3 F M) (u : Row α) : u ∈ team Y u := mem_insert_self _ _

theorem sparse (Y : Scene 3 F M) (A : Finset (Row α)) :
    Routing.Sparse (hardEdges Y A) (reserve Y) := by
  intro E j
  have a : #(E.biUnion id) = #E * 2 := by
    rw [card_biUnion]
    · have h : ∀ i ∈ E, #(id i) = 2 := by
        intro i l'
        obtain ⟨x,y,z',rfl⟩ := mem_hardEdges.mp (j l')
        exact pair_size z'.1.typeB.1.ne
      rw [sum_congr rfl h,sum_const]
      rfl
    exact fun _ h _ g n => hard_disjoint (j h) (j g) n
  let V := Routing.words (reserve Y) E
  have b : #(V.biUnion id) ≤ #V * 2 := by
    apply unionBound
    intro i h
    obtain ⟨e',l',k'⟩ := mem_biUnion.mp h
    obtain ⟨u,x,rfl⟩ := mem_image.mp k'
    obtain ⟨_,d',_⟩ := ends (j l') x
    obtain ⟨v,y⟩ := d'.1.2.1
    rw [id,team_eq y,pair_size y.1.ne]
  have c : E.biUnion id ⊆ V.biUnion id := by
    intro u h
    obtain ⟨i,x,m⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨team Y u,mem_biUnion.mpr ⟨i,x,mem_image_of_mem _ m⟩,team_in Y u⟩
  have d' := card_le_card c
  change #E ≤ #V
  omega

end PrivateCover.Full.Three
