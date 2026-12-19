import Std

/-!
Numerical deductions for four-set families.
Javi Lopez, with OpenAI Codex. MIT licence.

Use signed integers for the deficit q. Rows are counted by n, active
faces by p, packing size by m, the long-book term by L and the cost
of additional five-point supports by b.
-/

namespace MultiplicityBalance

theorem privatePrice (a L b c : Int)
    (kind : (a = 0 ∧ L = 0 ∧ b = 0 ∧ c = 4) ∨
            (a = 1 ∧ L = 0 ∧ b = 0 ∧ c = 3) ∨
            (a = 2 ∧ L = 0 ∧ b = 0 ∧ c ≤ 2) ∨
            (a ≥ 3 ∧ L = a - 3 ∧ b = 0 ∧ c = 1) ∨
            (a = 2 ∧ L = 0 ∧ b = 1 ∧ c ≤ 3) ∨
            (a = 3 ∧ L = 0 ∧ b = 1 ∧ c ≤ 2) ∨
            (a = 4 ∧ L = 0 ∧ b = 3 ∧ c ≤ 3)) :
    c ≤ 4 - a + L + b := by omega

theorem combination (n p m q x₁ x₂ x₃ x₄ L b s τ : Int)
    (members : n = m + x₁ + x₂ + x₃ + x₄)
    (faces : 16 * m - q = 4 * m + x₁ + 2 * x₂ + 3 * x₃ + 4 * x₄)
    (direct : τ ≤ 4 * m - x₁ + L + b + x₃ + x₄)
    (linear : 5 * τ ≤ n + p - L - s) :
    6 * τ ≤ 18 * m + p - n - q + b - x₄ - s := by omega

theorem integerCriterion (n p m q b x₄ s τ : Int)
    (combined : 6 * τ ≤ 18 * m + p - n - q + b - x₄ - s)
    (test : p - n + b ≤ q + x₄ + s + 5) : τ ≤ 3 * m := by omega

theorem excess (a b c k : Int)
    (sizes : a ≥ 0 ∧ b ≥ 0 ∧ c ≥ 0 ∧ a + b + c ≤ 4)
    (counted : k ≤ a)
    (weight : a + 3*b + 4*c ≥ 4)
    (equality : a + 3*b + 4*c = 4 → k = 0) :
    7*(a + 3*b + 4*c - 4) ≥ 4*k + b - a := by
  by_cases hc : c = 0
  · by_cases hb : b ≤ 1
    · by_cases hb0 : b = 0 <;> omega
    · omega
  · omega

theorem parity (x y z : Int)
    (f : x + y ≤ 3) (g : x + z ≤ 3) (h : y + z ≤ 3) :
    x + y < 3 ∨ x + z < 3 ∨ y + z < 3 := by omega

theorem terminalBound (D H n₁ n₂ n₃ n₄ p' n' K : Int)
    (low : 2*D ≤ 3*n₃ + 8*n₄) (nonneg : n₃ ≥ 0)
    (count : n₁ + 2*n₂ + 3*n₃ + 4*n₄ ≤ 3*D)
    (odd : K ≥ n₁)
    (high : 7*(3*n₁ + 6*n₂ + 4*n₃ - 4*H) ≥ 4*K + 2*n₂ - 3*n₁)
    (total : p' = D + H) (deficit : D ≤ 4*(p' - n')) :
    7*p' ≤ 68*(p' - n') := by omega

theorem regularGain (n p h s n' p' : Int)
    (rows : n' = n - 4 * h) (labels : p' = p - h - s)
    (steps : h ≤ 4 * s) (terminal : 7 * p' ≤ 68 * (p' - n')) :
    68 * n - 61 * p ≤ 783 * s := by omega

theorem nearRegular (n p m q x₄ s τ : Int)
    (combined : 6 * τ ≤ 18 * m + p - n - q - x₄ - s)
    (gain : 68 * n - 61 * p ≤ 783 * s)
    (degree : q ≥ 0) (contacts : x₄ ≥ 0)
    (density : 851 * n ≥ 844 * p) : τ ≤ 3 * m := by omega

theorem regularFactor (n m s τ : Int)
    (gain : 7 * n ≤ 783 * s)
    (direct : τ ≤ 18 * m - 2 * n)
    (linear : 5 * τ ≤ 2 * n - s) :
    9389 * τ ≤ (3 * 9389 - 105) * m := by omega

#print axioms privatePrice
#print axioms combination
#print axioms integerCriterion
#print axioms excess
#print axioms parity
#print axioms terminalBound
#print axioms regularGain
#print axioms nearRegular
#print axioms regularFactor

end MultiplicityBalance
