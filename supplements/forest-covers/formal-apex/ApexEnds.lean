module

public import ApexCross

/-! Strict expansion at a single point and at the two exceptional points. -/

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

theorem Rigid.another (h : Rigid G) (a : x ∈ ground G) (y : α) : ∃ z, Adj G x z ∧ z ≠ y := by
  have i : Independent G {x} := by
    intro u m v n e
    exact e.1 ((mem_singleton.mp m).trans (mem_singleton.mp n).symm)
  have k := h.expands _ (singleton_subset_iff.mpr a) (singleton_nonempty _) i
  rw [card_singleton] at k
  obtain ⟨z,l,w⟩ := exists_mem_ne k y
  obtain ⟨u,n,p⟩ := mem_neighbours.mp l
  exact ⟨z,(mem_singleton.mp n) ▸ p,w⟩

theorem Strip.left_end (h : Strip G a b n v₀) :
    Adj G a (v₀ 0) ∨ Adj G b (v₀ 0) := by
  have k := h.large
  have m := (h.step (i₀ := 0) (by omega)).left
  obtain ⟨z,p,q⟩ := h.graph.another m (v₀ 1)
  by_cases f : z = a
  · exact .inl (f ▸ p.flip)
  by_cases e : z = b
  · exact .inr (e ▸ p.flip)
  obtain ⟨i,w,rfl⟩ := h.classify p.right f e
  have := h.edge_indices (by omega : 0 < n) w p
  exact False.elim (q (congrArg v₀ (by omega)))

theorem Strip.right_end (h : Strip G a b n v₀) :
    Adj G a (v₀ (n-1)) ∨ Adj G b (v₀ (n-1)) := h.reverse.left_end

theorem Strip.inside_or_end (h : Strip G a b n v₀) (e : ¬Adj G a b)
    (d : ∀ i, 0 < i → i+1 < n → ¬Adj G a (v₀ i)) :
    ∀ x, Adj G a x → x ∈ ({v₀ 0,v₀ (n-1)} : Row α) := by
  intro x f
  obtain ⟨i,k,rfl⟩ := h.classify f.right f.1.symm (fun u => e (u ▸ f))
  simp only [mem_insert,mem_singleton]
  by_cases p : i = 0
  · exact .inl (congrArg v₀ p)
  by_cases q : i = n-1
  · exact .inr (congrArg v₀ q)
  exact False.elim (d _ (by omega) (by omega) f)

theorem Strip.no_interior (h : Strip G a b (2*k₀) v₀)
    (u : Adj G b (v₀ 0)) (v : Adj G b (v₀ (2*k₀-1))) :
    ∀ x, Adj G a x → x ∈ ({v₀ 0,v₀ (2*k₀-1)} : Row α) := by
  apply h.inside_or_end h.even_apart
  intro i p q e
  by_cases d : i % 2 = 0
  · have := h.cross_at (i₀ := i) (j₀ := 2*k₀-1) (by omega) (by omega) d (by omega) e v
    omega
  have := h.swap.cross_at (i₀ := 0) (j₀ := i) p (by omega) rfl (by omega) u e
  omega

theorem Strip.separate_ends (h : Strip G a b (2*k₀) v₀)
    (u : Adj G a (v₀ 0)) (v : Adj G a (v₀ (2*k₀-1))) : False := by
  have w := h.swap.no_interior u v
  obtain ⟨x,g,k⟩ := h.graph.another h.second (v₀ 0)
  have t := (mem_insert.mp (w _ g)).resolve_left k
  have q : Adj G b (v₀ (2*k₀-1)) := (mem_singleton.mp t) ▸ g
  obtain ⟨y,f,l⟩ := h.graph.another h.second (v₀ (2*k₀-1))
  have p := mem_insert.mp (w _ f)
  have s : Adj G b (v₀ 0) := (p.resolve_right (fun m => l (mem_singleton.mp m))) ▸ f
  have e := h.no_interior s q
  have i : Independent G {a,b} := by
    intro _ c _ d r
    simp only [mem_insert,mem_singleton] at c d
    rcases c with rfl | rfl <;> rcases d with rfl | rfl <;>
      first | exact r.1 rfl | exact h.even_apart r | exact h.even_apart r.flip
  have m := h.graph.expands _ (insert_subset h.first
    (singleton_subset_iff.mpr h.second)) (insert_nonempty _ _) i
  have j : neighbours G {a,b} ⊆ {v₀ 0,v₀ (2*k₀-1)} := by
    intro z b
    obtain ⟨_,r,t⟩ := mem_neighbours.mp b
    rcases mem_insert.mp r with rfl | r
    · exact e _ t
    exact w _ ((mem_singleton.mp r) ▸ t)
  rw [card_pair_eq_two_iff.mpr h.diff] at m
  exact (not_lt_of_ge ((card_le_card j).trans card_le_two)) m

end Representatives.Positions.Forests.ApexProof
