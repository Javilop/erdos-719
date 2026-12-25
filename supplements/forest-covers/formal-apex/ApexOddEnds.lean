module

public import ApexOdd

/-! Every endpoint of a long odd path has both exceptional neighbours. -/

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


theorem Strip.force_last (h : Strip G a b (2*k₀+1) v₀) (q : 2 ≤ k₀)
    (e : Adj G a (v₀ (2*k₀))) : Adj G b (v₀ (2*k₀)) := by
  by_contra miss
  have p := h.run_located (s₀ := 0) (k₀ := k₀) (by omega)
  have w := p.single h (i₀ := 2*k₀) (by omega) (by omega) e
  have size := alternate_size v₀ 1 k₀
  have l := card_insert_le (v₀ 0) (alternate v₀ 1 k₀)
  apply h.test (C := insert (v₀ 0) (alternate v₀ 1 k₀)) w (by omega)
    (by omega) (fun u => False.elim (h.odd_apart q u))
  · intro i d g
    by_cases t : i = 0
    · subst i;exact .right (mem_insert_self _ _)
    by_cases t : i = 2*k₀
    · subst i;exact .edge (mem_insert_self _ _)
    by_cases t : i % 2 = 0
    · exact False.elim (h.odd_block (by omega) (by omega) t g)
    exact .right (mem_insert_of_mem (alternate_in _ (by omega) (by omega) (by omega)))
  · intro i d g
    by_cases t : i = 0
    · subst i;exact .right (mem_insert_self _ _)
    by_cases t : i = 2*k₀
    · subst i;exact False.elim (miss g)
    by_cases t : i % 2 = 0
    · exact False.elim (h.swap.odd_block (by omega) (by omega) t g)
    exact .right (mem_insert_of_mem (alternate_in _ (by omega) (by omega) (by omega)))
  intro i d
  by_cases t : i % 2 = 0
  · exact .right (mem_insert_of_mem (alternate_in _ (by omega) (by omega) (by omega)))
  exact .left (mem_insert_of_mem (alternate_in _ (by omega) (by omega) (by omega)))

theorem Strip.odd_last (h : Strip G a b (2*k₀+1) v₀) (q : 2 ≤ k₀) :
    Adj G a (v₀ (2*k₀)) := by
  rcases h.right_end with e | e
  · exact e
  exact h.swap.force_last q e

theorem Strip.odd_first (h : Strip G a b (2*k₀+1) v₀) (q : 2 ≤ k₀) :
    Adj G a (v₀ 0) := by
  have u := h.reverse.odd_last q
  simpa only [Nat.add_sub_cancel,Nat.sub_self] using u

end Representatives.Positions.Forests.ApexProof
