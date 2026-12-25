module

public import ApexCharge

/-! Even paths. Two exceptional neighbours in suitable order can only use opposite endpoints. -/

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

theorem first_edge_cut (h : Strip G a b (2*k₀) v₀) (p : Batch G J m)
    (b : k₀+1 ≤ m) (q : ({v₀ 0,v₀ 1} : Row α) ∈ J) : False := by
  have large := h.large
  have size := alternate_size v₀ 2 (k₀-1)
  apply h.pay_pair (C := alternate v₀ 2 (k₀-1)) p (by omega)
  intro i t
  by_cases r : i = 0
  · subst i;exact .edge q
  by_cases d : i % 2 = 0
  · exact .left (alternate_in _ (by omega) (by omega) (by omega))
  exact .right (alternate_in _ (by omega) (by omega) (by omega))

theorem last_edge_cut (h : Strip G a b (2*k₀) v₀) (p : Batch G J m)
    (b : k₀+1 ≤ m) (q : ({v₀ (2*k₀-2),v₀ (2*k₀-2+1)} : Row α) ∈ J) : False := by
  have large := h.large
  have size := alternate_size v₀ 1 (k₀-1)
  apply h.pay_pair (C := alternate v₀ 1 (k₀-1)) p (by omega)
  intro i t
  by_cases r : i = 2*k₀-2
  · subst i;exact .edge q
  by_cases d : i % 2 = 1
  · exact .left (alternate_in _ (by omega) (by omega) (by omega))
  exact .right (alternate_in _ (by omega) (by omega) (by omega))

theorem Strip.even_apart (h : Strip G a b (2*k₀) v₀) : ¬Adj G a b := by
  intro e
  have q := h.run_located (s₀ := 0) (k₀ := k₀) (by omega)
  have := h.large
  exact first_edge_cut h (q.both h e) le_rfl (mem_insert_of_mem
    (run_in v₀ (i₀ := 0) (by omega) (by omega) (by omega)))

theorem Strip.cross (h : Strip G a b (2*k₀) v₀) (s : i₀ ≤ j₀) (l : j₀ < k₀)
    (e : Adj G a (v₀ (2*i₀))) (f : Adj G b (v₀ (2*j₀+1))) :
    i₀ = 0 ∧ j₀+1 = k₀ := by
  have u := h.run_located (s₀ := 0) (k₀ := i₀) (by omega)
  have v := h.run_located (s₀ := 2*i₀+1) (k₀ := j₀-i₀) (by omega)
  have w := h.run_located (s₀ := 2*j₀+2) (k₀ := k₀-j₀-1) (by omega)
  have z := (u.join h v (by intros;omega)).join h w (by intros;omega)
  have g := z.double h (i₀ := 2*i₀) (j₀ := 2*j₀+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) e f
  constructor
  · by_contra ng
    exact first_edge_cut h g (by omega)
      (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_union_left _
        (run_in v₀ (i₀ := 0) (by omega) (by omega) (by omega))))))
  by_contra ng
  exact last_edge_cut h g (by omega)
    (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
      (run_in v₀ (by omega) (by omega) (by omega)))))

theorem Strip.cross_at (h : Strip G a b (2*k₀) v₀)
    (s : i₀ < j₀) (l : j₀ < 2*k₀) (u : i₀ % 2 = 0) (v : j₀ % 2 = 1)
    (e : Adj G a (v₀ i₀)) (f : Adj G b (v₀ j₀)) : i₀ = 0 ∧ j₀+1 = 2*k₀ := by
  have := h.cross (i₀ := i₀/2) (j₀ := j₀/2) (by omega) (by omega)
    (by rw [show 2*(i₀/2) = i₀ by omega];exact e)
    (by rw [show 2*(j₀/2)+1 = j₀ by omega];exact f)
  omega

end Representatives.Positions.Forests.ApexProof
