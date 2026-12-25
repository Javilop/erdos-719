module

public import ApexStrip

/-! Bookkeeping for disjoint edges inside the link. A batch has a specified cardinality. -/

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

variable {v₀ : ℕ → α} {i₀ j₀ k₀ l₀ : ℕ}

structure Batch (G J : Family α) (m : ℕ) : Prop where
  subset : J ⊆ G
  matchset : Matching J
  count : #J = m

omit [DecidableEq α] in
theorem Batch.empty (G : Family α) : Batch G ∅ 0 :=
  ⟨empty_subset _,by simp [Matching],card_empty⟩

theorem Batch.more (p : Batch G J m) (q : Adj G x y) (a : x ∉ ground J) (b : y ∉ ground J) :
    Batch G (insert {x,y} J) (m+1) := by
  refine ⟨insert_subset q.2 p.subset,p.matchset.add ?_,?_⟩
  · apply disjoint_left.mpr
    intro z l
    simp only [mem_insert,mem_singleton] at l
    rcases l with rfl | rfl
    · exact a
    exact b
  rw [card_insert_of_notMem (fun i => a (in_ground i (mem_insert_self _ _))),p.count]

theorem Batch.merge (p : Batch G J m) (r : Batch G R n) (o : Sets 2 G)
    (e : Disjoint (ground J) (ground R)) : Batch G (J ∪ R) (m+n) := by
  have apart : ∀ t ∈ J, ∀ u ∈ R, Disjoint t u :=
    fun t a u b => disjoint_left.mpr fun _ l q => disjoint_left.mp e (in_ground a l) (in_ground b q)
  refine ⟨union_subset p.subset r.subset,?_,?_⟩
  · intro t i u j k
    rcases mem_union.mp i with a | a <;> rcases mem_union.mp j with b | b
    · exact p.matchset _ a _ b k
    · exact apart t a u b
    · exact (apart u b t a).symm
    exact r.matchset _ a _ b k
  have b : Disjoint J R := by
    apply disjoint_left.mpr
    intro t a c
    obtain ⟨_,i⟩ := card_pos.mp (by rw [o _ (p.subset a)];decide : 0 < #t)
    exact disjoint_left.mp (apart _ a _ c) i i
  rw [card_union_of_disjoint b,p.count,r.count]

theorem ground_more (J : Family α) (t : Row α) :
    ground (insert t J) = t ∪ ground J := by rw [ground,biUnion_insert];rfl

theorem ground_merge (J R : Family α) : ground (J ∪ R) = ground J ∪ ground R := by
  rw [ground,union_biUnion];rfl

theorem Strip.avoid (h : Strip G a b n v₀) (i : i₀ < n) :
    v₀ i₀ ≠ a ∧ v₀ i₀ ≠ b := by
  have k := (mem_sdiff.mp (h.path.on _ i)).2
  simpa only [mem_insert,mem_singleton,not_or] using k

theorem Strip.classify (h : Strip G a b n v₀) (m : x ∈ ground G)
    (s : x ≠ a) (t : x ≠ b) : ∃ i < n, v₀ i = x :=
  h.path.point (mem_sdiff.mpr ⟨m,fun j => (mem_insert.mp j).elim s (fun k => t (mem_singleton.mp k))⟩)

theorem Strip.step (h : Strip G a b n v₀) (i : i₀+1 < n) :
    Adj G (v₀ i₀) (v₀ (i₀+1)) :=
  ⟨h.path.distinct (by omega) i (by omega),(mem_induced.mp (h.path.edge _ i)).1⟩

theorem Strip.edge_indices (h : Strip G a b n v₀) (i : i₀ < n) (j : j₀ < n)
    (e : Adj G (v₀ i₀) (v₀ j₀)) : i₀ + 1 = j₀ ∨ j₀ + 1 = i₀ := by
  obtain ⟨k,s,r⟩ := h.path.consecutive (e.restrict (h.path.on i₀ i) (h.path.on j₀ j)).2
  have p := mem_insert_self (v₀ k) ({v₀ (k+1)} : Row α)
  have q : v₀ (k+1) ∈ ({v₀ k,v₀ (k+1)} : Row α) := mem_insert_of_mem (mem_singleton_self _)
  rw [r] at p q
  simp only [mem_insert,mem_singleton] at p q
  have z : i₀ ≠ j₀ := fun l => e.1 (l ▸ rfl)
  have l : ∀ r < n, v₀ r = v₀ i₀ ∨ v₀ r = v₀ j₀ → r = i₀ ∨ r = j₀ :=
    fun r m a => a.imp (h.path.inj r m i₀ i) (h.path.inj r m j₀ j)
  have := l k (by omega) p
  have := l _ s q
  omega

end Representatives.Positions.Forests.ApexProof
