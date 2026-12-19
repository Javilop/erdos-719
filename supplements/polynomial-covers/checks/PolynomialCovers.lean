/-
 Javi Lopez, with OpenAI Codex (GPT-6).
 Exact regression checks for the algebraic steps in Face covers with a
 polynomial size bound. The combinatorial and expectation bounds are inputs.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PolynomialCovers

/-- Lemma 5 after division by the packing number. -/
theorem graphBound (k z w e α size : ℚ) (hk : 4 ≤ k)
    (hw : k - 1 - z < w) (ha : α < z)
    (hs : 2 * (k - w) + e ≤ size)
    (he : (k-2)*w - ((k-2)*(k-1)/2)*α ≤ e) :
    2*k+(k-4)*(k-1-z)-((k-2)*(k-1)/2)*z < size := by
  have b := mul_le_mul_of_nonneg_left hw.le (sub_nonneg.mpr hk)
  have hc : 0 < (k-2)*(k-1)/2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have c := mul_lt_mul_of_pos_left ha hc
  linarith only [hs, he, b, c]

/-- Variables and pair repairs give a strict saving above the target. -/
theorem priceBudget (k z w p c r : ℚ) (hp : 0 < p)
    (hw : k - 1 - z < w)
    (cert : z ≤ (k-1-z)*p-r-c) :
    z < w*p-c-r := by
  have q := mul_lt_mul_of_pos_right hw hp
  linarith only [q, cert]

/-- Lemma 7, after multiplying through by the squares of the normalizers. -/
theorem sampleBound (x rhs a : ℚ) (hr : 0 ≤ rhs)
    (ha : 0 < a) (cs : (a*x)^2 ≤ a^2*x*rhs) : x ≤ rhs := by
  by_contra! h
  have b := mul_pos (mul_pos (mul_pos ha ha) (lt_of_le_of_lt hr h)) (sub_pos.mpr h)
  linarith only [cs,b]

/-- Lemma 8 with the number of rows of small order taken into account. -/
theorem totalPrice (n x r B d a : ℚ) (hd : 0 ≤ d)
    (hw : d ≤ a) (hs : x ≤ B) (count : x ≤ (n-r)*a) :
    (x + r*d)*a ≤ n*d*a + (a-d)*B := by
  have i := mul_le_mul_of_nonneg_left count hd
  have j := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hw)
  linarith only [i,j]

/-- Lemma 9 with the expected number of sampled owners normalized to one. -/
theorem survivorContradiction (A rows survivors α : ℚ)
    (ha : 0 < A) (hn : rows = A)
    (keep : (19/32)*rows ≤ survivors)
    (ind : 2*survivors ≤ A*α) (pack : α ≤ 1) : False := by
  have i := mul_le_mul_of_nonneg_left pack ha.le
  linarith only [ha, hn, keep, ind, i]

#print axioms graphBound
#print axioms priceBudget
#print axioms sampleBound
#print axioms totalPrice
#print axioms survivorContradiction
end PolynomialCovers
