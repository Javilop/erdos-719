module

public import ForestRank

/-! Ordinary finite graphs, matchings and the matching test in Section 2. -/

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


def Adj (G : Family α) (x y : α) := x ≠ y ∧ ({x,y} : Row α) ∈ G

def near (G : Family α) (x : α) :=
  (ground G).filter fun y => Adj G x y

def neighbours (G : Family α) (X : Row α) := X.biUnion (near G)

def Independent (G : Family α) (X : Row α) :=
  ∀ x ∈ X, ∀ y ∈ X, ¬Adj G x y

def Expands (G : Family α) :=
  ∀ X ⊆ ground G, X.Nonempty → Independent G X → #X < #(neighbours G X)

def Meet (C t : Row α) := ∃ x ∈ C, x ∈ t

def Matching (J : Family α) := ∀ p ∈ J, ∀ q ∈ J, p ≠ q → Disjoint p q

def Weak (G : Family α) :=
  ∃ J ⊆ G, J.Nonempty ∧ Matching J ∧ ∃ C, #C ≤ #J ∧
    ∀ t ∈ G, t ∉ J → Meet (ground J) t → Meet C t

def induced (G : Family α) (W : Row α) := G.filter (· ⊆ W)

theorem mem_induced : t ∈ induced G W ↔ t ∈ G ∧ t ⊆ W := mem_filter

theorem induced_sub (G : Family α) (W : Row α) : induced G W ⊆ G := filter_subset _ _

theorem induced_ground (G : Family α) (W : Row α) : ground (induced G W) ⊆ W := by
  intro x a
  obtain ⟨_,m,h⟩ := mem_ground.mp a
  exact (mem_induced.mp m).2 h

theorem in_edge (o : Sets 2 G) (m : t ∈ G) (h : x ∈ t) :
    ∃ y, Adj G x y ∧ t = {x,y} := by
  obtain ⟨u,v,n,rfl⟩ := card_eq_two.mp (o _ m)
  rcases mem_insert.mp h with rfl | l
  · exact ⟨v,⟨n,m⟩,rfl⟩
  have e := mem_singleton.mp l
  subst v
  exact ⟨u,⟨n.symm,by rw [pair_comm];exact m⟩,pair_comm _ _⟩

theorem Adj.flip (h : Adj G x y) : Adj G y x :=
  ⟨h.1.symm,by rw [pair_comm];exact h.2⟩

theorem Adj.left (h : Adj G x y) : x ∈ ground G :=
  in_ground h.2 (mem_insert_self _ _)

theorem Adj.right (h : Adj G x y) : y ∈ ground G := h.flip.left

theorem Adj.restrict (h : Adj G x y) (a : x ∈ W) (b : y ∈ W) : Adj (induced G W) x y :=
  ⟨h.1,mem_induced.mpr ⟨h.2,insert_subset a (singleton_subset_iff.mpr b)⟩⟩

theorem mem_near : y ∈ near G x ↔ Adj G x y :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.right,h⟩⟩

theorem mem_neighbours : y ∈ neighbours G X ↔ ∃ x ∈ X, Adj G x y := by
  simp only [neighbours,mem_biUnion,mem_near]

theorem neighbours_ground (G : Family α) (X : Row α) : neighbours G X ⊆ ground G := by
  intro _ m
  obtain ⟨_,_,a⟩ := mem_neighbours.mp m
  exact a.right

theorem Independent.shrink (p : Independent G X) (m : Y ⊆ X) : Independent G Y :=
  fun _ a _ b => p _ (m a) _ (m b)

theorem Independent.away (p : Independent G X) : Disjoint X (neighbours G X) := by
  apply disjoint_left.mpr
  intro y m q
  obtain ⟨x,a,b⟩ := mem_neighbours.mp q
  exact p x a y m b

omit [DecidableEq α] in
theorem Meet.more (a : Meet C t) (b : C ⊆ H) : Meet H t := by
  obtain ⟨x,m,n⟩ := a
  exact ⟨x,b m,n⟩

omit [DecidableEq α] in
theorem Matching.shrink (p : Matching J) (h : M ⊆ J) : Matching M :=
  fun _ a _ b n => p _ (h a) _ (h b) n

omit [DecidableEq α] in
theorem Matching.equal (p : Matching J) (m : t ∈ J) (n : u ∈ J) (a : x ∈ t) (b : x ∈ u) :
    t = u :=
  by_contra fun h => disjoint_left.mp (p _ m _ n h) a b

theorem Matching.add (p : Matching J) (h : Disjoint t (ground J)) :
    Matching (insert t J) := by
  intro r a s b n
  rcases mem_insert.mp a with rfl | i
  · exact disjoint_left.mpr fun _ m l => disjoint_left.mp h m
      (in_ground ((mem_insert.mp b).resolve_left n.symm) l)
  rcases mem_insert.mp b with rfl | j
  · exact disjoint_left.mpr fun _ m l => disjoint_left.mp h l (in_ground i m)
  exact p _ i _ j n

end Representatives.Positions.Forests.ApexProof
