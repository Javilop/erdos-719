module

public import ApexEnds

/-! Exclude even paths by stopping just before the first neighbour of the second exceptional point. -/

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

theorem Strip.even_gap (h : Strip G a b (2*k₀) v₀)
    (u : Adj G a (v₀ 0)) (v : Adj G b (v₀ (2*k₀-1))) :
    ∃ t, 0 < t ∧ t < k₀ ∧
      (∀ i < 2*k₀, Adj G a (v₀ i) → i = 0 ∨ (i < 2*t ∧ i % 2 = 1)) ∧
      ∀ i < 2*k₀, Adj G b (v₀ i) → 2*t ≤ i := by
  have large := h.large
  have p : ∃ t, t < 2*k₀ ∧ Adj G b (v₀ t) := ⟨_,by omega,v⟩
  let j := Nat.find p
  have q : j < 2*k₀ ∧ Adj G b (v₀ j) := Nat.find_spec p
  have z : j ≠ 0 := fun e => h.swap.separate_ends (e ▸ q.2) v
  have even : j % 2 = 0 ∨ j+1 = 2*k₀ := by
    by_cases c : j % 2 = 0
    · exact .inl c
    exact .inr (h.cross_at (i₀ := 0) (j₀ := j) (by omega) q.1 rfl (by omega) u q.2).2
  refine ⟨j/2,by omega,by omega,?_,?_⟩
  · intro i l d
    by_cases g : i = 0
    · exact .inl g
    have r : i + 1 < 2*k₀ := by
      by_contra ng
      have e : i = 2*k₀-1 := by omega
      exact h.separate_ends u (e ▸ d)
    have c : i % 2 = 1 := by
      by_contra ng
      have := h.cross_at (i₀ := i) (j₀ := 2*k₀-1) (by omega) (by omega)
        (by omega) (by omega) d v
      omega
    refine .inr ⟨?_,c⟩
    by_contra ng
    have := h.swap.cross_at (i₀ := j) (j₀ := i) (by omega) l (by omega) c q.2 d
    omega
  intro i l d
  have f : j ≤ i := Nat.find_min' p ⟨l,d⟩
  omega

theorem Strip.even_impossible (h : Strip G a b (2*k₀) v₀)
    (u : Adj G a (v₀ 0)) (v : Adj G b (v₀ (2*k₀-1))) : False := by
  obtain ⟨t,s,l,c,d⟩ := h.even_gap u v
  have w := h.run_located (s₀ := 1) (k₀ := t-1) (by omega)
  have f := w.single h (i₀ := 0) (by omega) (by omega) u
  let J := insert ({a,v₀ 0} : Row α) (run v₀ 1 (t-1))
  let C := alternate v₀ 1 t
  have g : b ∉ ground J := by
    unfold J
    rw [ground_more]
    simp only [mem_union,mem_insert,mem_singleton,not_or]
    exact ⟨⟨h.diff.symm,(h.avoid (show 0 < 2*k₀ by omega)).2.symm⟩,w.not_first h.swap⟩
  have m : ∀ i < 2*k₀, 2*t ≤ i → v₀ i ∉ ground J := by
    intro i j k
    unfold J
    rw [ground_more]
    simp only [mem_union,mem_insert,mem_singleton,not_or]
    exact ⟨⟨(h.avoid j).1,h.path.distinct j (by omega) (by omega)⟩,w.misses h j (by omega)⟩
  have size : #C ≤ t-1+1 := (alternate_size _ _ _).trans (by omega)
  apply h.test f (by omega) size (fun e => False.elim (h.even_apart e))
  · intro i j e
    rcases c i j e with rfl | ⟨r,z⟩
    · exact .edge (mem_insert_self _ _)
    exact .right (alternate_in _ (by omega) (by omega) z)
  · intro i j e
    exact .avoid g (m i j (d i j e))
  intro i j
  by_cases k : 2*t ≤ i
  · exact .avoid (m _ (by omega) k) (m _ j (by omega))
  by_cases z : i % 2 = 1
  · exact .left (alternate_in _ (by omega) (by omega) z)
  exact .right (alternate_in _ (by omega) (by omega) (by omega))

theorem Strip.no_even (h : Strip G a b (2*k₀) v₀) : False := by
  rcases h.left_end with p | p <;> rcases h.right_end with q | q
  · exact h.separate_ends p q
  · exact h.even_impossible p q
  · exact h.swap.even_impossible p q
  exact h.swap.separate_ends p q

end Representatives.Positions.Forests.ApexProof
