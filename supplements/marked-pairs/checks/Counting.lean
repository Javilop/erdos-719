/-
 Javi Lopez, with OpenAI Codex (GPT-6).
 Quantitative steps for the bound from rank 16383.
 The combinatorial counting hypotheses are explicit.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MarkedPairs

/-- Summing the deletion inequalities with red edges and unmarked triangles.
    n = order, m = edge count, b = red edge count, t = triangles with no red edge.
    D = sum of degrees, D2 = sum of squares. L, J, U are the summed losses.
    The input V is the sum of (y - degree)^2. -/
theorem deletion (n m b t T D D2 L J U V y α : ℚ)
    (pn : 0 < n)
    (sq : V = n*y^2 - 2*y*D + D2) (nonneg : 0 ≤ V)
    (edgeLoss : L = D2 - 3*T) (redLoss : T-t ≤ J)
    (triangleLoss : 3*t ≤ U)
    (induction :
       2*y*(n*n-n-D) - (n*m-L) - 3*(n*b-J) - (n*t-U)
         ≤ n*y*(y+2)*(α-1)) :
    2*y*n-m-3*b-t ≤ y*(y+2)*α := by
  apply le_of_mul_le_mul_left _ pn
  linarith only [sq, nonneg, edgeLoss, redLoss, triangleLoss, induction]

/-- Divide all expected counts by the expected sample size.
    w is the normalized expected number of selected pairs. -/
theorem graphTest (w a z k : ℚ)
    (pw : 0 < w) (pa : 0 < a) (pz : 0 < z)
    (mass : 1 < a*z) (enough : a*z ≤ w)
    (bound : 4*(a*z-1)*w ≤ 2*(a*z-1)*(a*z+1)+a*w*k) :
    2*(a*z-1)^2 ≤ a^2*z*k := by
  apply le_of_mul_le_mul_left _ pw
  have h : 0 ≤ (a*z-1)*(a*z+1)*(w-a*z) := by
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have f := mul_le_mul_of_nonneg_left bound (mul_nonneg pa.le pz.le)
  linarith only [h, f]

/-- Last budget calculation after the combinatorial reductions. -/
theorem budget (charge : ℚ) (hc : charge ≤ 246319/1000000) :
    251/250 < (16384-6) * ((12518 : ℚ)/(10000*16384)) - charge := by
  linarith

#print axioms deletion
#print axioms graphTest
#print axioms budget
end MarkedPairs
