module

public import ApexCrossing

/-! Local payments with some labels already available at the centre y. A mixed packed row reserves its third point at y. -/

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


structure Desk (G : Family α) (y : α) (X : Row α) (Q B : Family α) (n : ℕ) : Prop where
  subset : Q ⊆ G
  disjoint : Matching Q
  avoids : Disjoint X (ground Q)
  paid : Paid B n
  tags : Q ⊆ B
  close : ∀ t ∈ G, Disjoint X t → Hits B (insert y t)

def Safe (Q : Family α) (y : α) (t : Row α) :=
  (y ∉ t ∧ t ∉ Q) ∨ ∃ v, v ∉ ground Q ∧ t = {y,v}

def Free (Q : Family α) (y : α) (M : Family α) := ∀ t ∈ M, Safe Q y t

structure Spot (G : Family α) (y : α) (M H₀ E : Family α) (C : Row α) (m k : ℕ) : Prop where
  batch : Batch G M m
  labels : Sets 2 E
  cost : #E + #C ≤ k
  close : ∀ t ∈ G, t ∈ H₀ ∨ t ∈ E ∨ Meet C t
  tags : ∀ t ∈ M, y ∉ t → t ∈ H₀ ∨ t ∈ E

theorem Safe.single (n : y ∉ t) (v : t ∉ Q) : Safe Q y t := .inl ⟨n,v⟩

theorem Safe.mixed (n : v ∉ ground Q) : Safe Q y {y,v} := .inr ⟨v,n,rfl⟩

theorem Free.two (u : Safe Q y t) (v : Safe Q y s) : Free Q y {t,s} := by
  intro _ m
  rcases mem_insert.mp m with rfl | m
  · exact u
  exact (mem_singleton.mp m).symm ▸ v

theorem Free.three (u : Safe Q y t) (v : Safe Q y s) (w : Safe Q y p) :
    Free Q y {t,s,p} := by
  intro _ m
  rcases mem_insert.mp m with rfl | m
  · exact u
  exact Free.two v w _ m

theorem Safe.clear (h : Safe Q y t) (p : Sets 2 Q) (q : Sets 2 M) (l : t ∈ M)
    (b : x ≠ y) (a : x ∉ ground Q) : ¬Neighbour 2 (cone y Q) (insert x t) := by
  rcases h with ⟨n,w⟩ | ⟨v,n,rfl⟩
  · intro j
    have e : y ∉ insert x t := fun k => (mem_insert.mp k).elim b.symm n
    obtain ⟨r,i,f⟩ := covered_outside p e j
    have r : r ⊆ t := fun _ k => (mem_insert.mp (f k)).resolve_left fun d => a (d ▸ in_ground i k)
    exact w (eq_of_subset_of_card_le r (by rw [q _ l,p _ i]) ▸ i)
  intro j
  obtain ⟨_,m,d⟩ := j
  obtain ⟨z,i,rfl⟩ := mem_cone.mp m
  obtain ⟨w,t,r⟩ := exists_mem_ne d y
  obtain ⟨e,f⟩ := mem_inter.mp t
  have g := in_ground i ((mem_insert.mp f).resolve_left r)
  rcases mem_insert.mp e with s | s
  · exact a (s ▸ g)
  exact n ((mem_singleton.mp ((mem_insert.mp s).resolve_left r)) ▸ g)

theorem Free.clear (h : Free Q y M) (p : Sets 2 Q) (q : Sets 2 M) (b : x ≠ y)
    (a : x ∉ ground Q) : Clear (cone x M) (cone y Q) := by
  intro t m
  obtain ⟨u,i,rfl⟩ := mem_cone.mp m
  exact (h _ i).clear p q i b a

end Representatives.Positions.Forests.ApexProof
