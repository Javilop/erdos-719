module

public import ApexOddEnds

/-! A spoke at the second point and the resulting length bound. -/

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


theorem Strip.near_spoke (h : Strip G a b (2*k₀+1) v₀) (q : 2 ≤ k₀) :
    Adj G a (v₀ (2*k₀-1)) ∨ Adj G b (v₀ (2*k₀-1)) := by
  by_contra miss
  have p := h.run_located (s₀ := 0) (k₀ := k₀) (by omega)
  have w := p.single h (i₀ := 2*k₀) (by omega) (by omega) (h.odd_last q)
  let C := insert (v₀ 0) (insert (v₀ (2*k₀)) (alternate v₀ 1 (k₀-1)))
  have size : #C ≤ k₀+1 := by
    have := alternate_size v₀ 1 (k₀-1)
    have := card_insert_le (v₀ (2*k₀)) (alternate v₀ 1 (k₀-1))
    have := card_insert_le (v₀ 0) (insert (v₀ (2*k₀)) (alternate v₀ 1 (k₀-1)))
    unfold C
    omega
  have paid : ∀ i < 2*k₀+1, Adj G a (v₀ i) ∨ Adj G b (v₀ i) → v₀ i ∈ C := by
    intro i d e
    by_cases t : i = 0
    · subst i;exact mem_insert_self _ _
    apply mem_insert_of_mem
    by_cases t : i = 2*k₀
    · subst i;exact mem_insert_self _ _
    by_cases t : i = 2*k₀-1
    · subst i;exact False.elim (miss e)
    by_cases t : i % 2 = 0
    · exact False.elim (e.elim (h.odd_block (by omega) (by omega) t)
        (h.swap.odd_block (by omega) (by omega) t))
    exact mem_insert_of_mem (alternate_in _ (by omega) (by omega) (by omega))
  apply h.test w (by omega) size (fun u => False.elim (h.odd_apart q u))
    (fun i d g => .right (paid i d (.inl g))) (fun i d g => .right (paid i d (.inr g)))
  intro i d
  by_cases t : i = 2*k₀-1
  · apply Settled.right
    rw [show i+1 = 2*k₀ by omega]
    exact mem_insert_of_mem (mem_insert_self _ _)
  by_cases t : i = 2*k₀-2
  · exact .edge (mem_insert_of_mem (run_in _ (by omega) (by omega) (by omega)))
  by_cases t : i % 2 = 0
  · exact .right (mem_insert_of_mem (mem_insert_of_mem (alternate_in _ (by omega) (by omega)
      (by omega))))
  exact .left (mem_insert_of_mem (mem_insert_of_mem (alternate_in _ (by omega) (by omega)
    (by omega))))

theorem Strip.second_spoke (h : Strip G a b (2*k₀+1) v₀) (q : 2 ≤ k₀) :
    Adj G a (v₀ 1) ∨ Adj G b (v₀ 1) := by
  have u := h.reverse.near_spoke q
  rw [show 2*k₀+1-1-(2*k₀-1) = 1 by omega] at u
  exact u

theorem Strip.too_long (h : Strip G a b (2*k₀+1) v₀) (q : 3 ≤ k₀)
    (e : Adj G b (v₀ 1)) : False := by
  have p := h.run_located (s₀ := 2) (k₀ := 1) (by omega)
  have r := h.run_located (s₀ := 5) (k₀ := k₀-2) (by omega)
  have s := p.join h r (by intros;omega)
  have w := s.double h (i₀ := 0) (j₀ := 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (h.odd_first (by omega)) e
  have := alternate_size v₀ 7 (k₀-3)
  have := card_insert_le (v₀ 4) (alternate v₀ 7 (k₀-3))
  have := card_insert_le (v₀ 1) (insert (v₀ 4) (alternate v₀ 7 (k₀-3)))
  apply h.pay_pair (C := insert (v₀ 1) (insert (v₀ 4) (alternate v₀ 7 (k₀-3)))) w (by omega)
  intro i d
  by_cases t : i = 0
  · subst i;exact .right (mem_insert_self _ _)
  by_cases t : i = 1
  · subst i;exact .left (mem_insert_self _ _)
  by_cases t : i = 2
  · exact .edge (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
      (run_in _ (by omega) (by omega) (by omega)))))
  by_cases t : i = 3
  · subst i;exact .right (mem_insert_of_mem (mem_insert_self _ _))
  by_cases t : i = 4
  · subst i;exact .left (mem_insert_of_mem (mem_insert_self _ _))
  by_cases t : i = 5
  · exact .edge (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
      (run_in _ (by omega) (by omega) (by omega)))))
  by_cases t : i % 2 = 0
  · exact .right (mem_insert_of_mem (mem_insert_of_mem (alternate_in _ (by omega) (by omega)
      (by omega))))
  exact .left (mem_insert_of_mem (mem_insert_of_mem (alternate_in _ (by omega) (by omega)
    (by omega))))

theorem Strip.length (h : Strip G a b n v₀) : n = 3 ∨ n = 5 := by
  have l := h.large
  by_cases t : n % 2 = 0
  · have d : n = 2*(n/2) := by omega
    rw [d] at h
    exact False.elim h.no_even
  by_contra i
  have d : n = 2*(n/2)+1 := by omega
  rw [d] at h
  rcases h.second_spoke (by omega) with u | u
  · exact h.swap.too_long (by omega) u
  exact h.too_long (by omega) u

end Representatives.Positions.Forests.ApexProof
