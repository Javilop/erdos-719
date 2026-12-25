module

public import ApexDomains

/-! Verify matching reductions by checking the path edges, the spokes and the exceptional pair separately. -/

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

def Settled (J : Family α) (C : Row α) (x y : α) :=
  x ∈ C ∨ y ∈ C ∨ ({x,y} : Row α) ∈ J ∨ (x ∉ ground J ∧ y ∉ ground J)

theorem Settled.flip (h : Settled J C x y) : Settled J C y x := by
  unfold Settled at *
  rw [pair_comm]
  tauto

theorem Settled.edge (m : ({x,y} : Row α) ∈ J) : Settled J C x y := .inr (.inr (.inl m))

theorem Settled.left (m : x ∈ C) : Settled J C x y := .inl m

theorem Settled.right (m : y ∈ C) : Settled J C x y := .inr (.inl m)

theorem Settled.avoid (a : x ∉ ground J) (b : y ∉ ground J) : Settled J C x y :=
  .inr (.inr (.inr ⟨a,b⟩))

theorem Settled.more (h : Settled J C x y) (l : C ⊆ X) : Settled J X x y :=
  h.imp (@l _) (fun q => q.imp (@l _) id)

theorem Settled.ok (h : Settled J C x y) (p : ({x,y} : Row α) ∉ J)
    (q : Meet (ground J) {x,y}) : Meet C {x,y} := by
  rcases h with l | l | l | l
  · exact ⟨_,l,mem_insert_self _ _⟩
  · exact ⟨_,l,mem_insert_of_mem (mem_singleton_self _)⟩
  · exact False.elim (p l)
  obtain ⟨z,m,k⟩ := q
  rcases mem_insert.mp k with rfl | d
  · exact False.elim (l.1 m)
  exact False.elim (l.2 ((mem_singleton.mp d) ▸ m))

theorem Rigid.charge (h : Rigid G) (p : Batch G J m) (l : 0 < m)
    (q : #C ≤ m) (r : ∀ x y, Adj G x y → Settled J C x y) : False := by
  rw [←p.count] at l q
  apply h.stuck
  refine ⟨J,p.subset,card_pos.mp l,p.matchset,C,q,?_⟩
  intro t i j w
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp (h.size _ i)
  exact (r x y ⟨n,i⟩).ok j w

theorem Strip.test (h : Strip G a b n v₀) (p : Batch G J m) (l : 0 < m) (q : #C ≤ m)
    (ab : Adj G a b → Settled J C a b)
    (fa : ∀ i < n, Adj G a (v₀ i) → Settled J C a (v₀ i))
    (fb : ∀ i < n, Adj G b (v₀ i) → Settled J C b (v₀ i))
    (r : ∀ i, i+1 < n → Settled J C (v₀ i) (v₀ (i+1))) : False := by
  apply h.graph.charge p l q
  have f : ∀ x, Adj G a x → Settled J C a x := by
    intro x e
    by_cases g : x = b
    · subst x;exact ab e
    obtain ⟨i,t,rfl⟩ := h.classify e.right e.1.symm g
    exact fa i t e
  have g : ∀ x, Adj G b x → Settled J C b x := by
    intro x e
    by_cases d : x = a
    · subst x;exact (ab e.flip).flip
    obtain ⟨i,t,rfl⟩ := h.classify e.right d e.1.symm
    exact fb i t e
  intro x y e
  by_cases xa : x = a
  · subst x;exact f y e
  by_cases xb : x = b
  · subst x;exact g y e
  by_cases ya : y = a
  · subst y;exact (f x e.flip).flip
  by_cases yb : y = b
  · subst y;exact (g x e.flip).flip
  obtain ⟨i,u,rfl⟩ := h.classify e.left xa xb
  obtain ⟨j,v,rfl⟩ := h.classify e.right ya yb
  rcases h.edge_indices u v e with w | w
  · rw [←w];exact r _ (by omega)
  rw [←w];exact (r _ (by omega)).flip

theorem Strip.pay_pair (h : Strip G a b n v₀) (p : Batch G J m) (q : #C + 2 ≤ m)
    (r : ∀ i, i+1 < n → Settled J C (v₀ i) (v₀ (i+1))) : False := by
  have b : #(insert a (insert b C)) ≤ m := by
    have := card_insert_le a (insert b C)
    have := card_insert_le b C
    omega
  apply h.test p (by omega) b (fun _ => .left (mem_insert_self _ _))
    (fun _ _ _ => .left (mem_insert_self _ _))
    (fun _ _ _ => .left (mem_insert_of_mem (mem_insert_self _ _)))
  exact fun i k => (r i k).more ((subset_insert _ _).trans (subset_insert _ _))

end Representatives.Positions.Forests.ApexProof
