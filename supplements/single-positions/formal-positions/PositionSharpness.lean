module

public import PositionChains
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-! Theorem 2 for every real coefficient strictly less than five halves. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

namespace Sharp

theorem sharp_expansion (c : ℝ) (h : c < 5 / 2) :
    ∃ A : Family ℕ, Uniform A ∧ DoubleUse A ∧
      (∀ B ⊆ A, c * (#B : ℝ) ≤ (#(ground B) : ℝ)) ∧ ¬Good A := by
  have p : 0 < 5 - 2 * c := by linarith
  obtain ⟨n,l⟩ := exists_nat_gt (2 / (5 - 2 * c))
  obtain ⟨A,a,o,t,d,f,w⟩ := sharp_even n
  refine ⟨A,o,t,?_,w⟩
  intro B i
  by_cases e : B = A
  · subst B
    have q : (n : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (show n ≤ #A by omega)
    have g := ((div_lt_iff₀ p).mp l).trans_le (mul_le_mul_of_nonneg_right q p.le)
    have b : 5 * (#A : ℝ) = 2 * (#(ground A) : ℝ) + 2 := by exact_mod_cast d
    linarith
  have b : 5 * (#B : ℝ) ≤ 2 * (#(ground B) : ℝ) := by exact_mod_cast f _ i e
  have k := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) #B)
  linarith

end Sharp

end Representatives.Positions
