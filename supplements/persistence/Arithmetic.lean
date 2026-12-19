/-
Javi Lopez, with OpenAI Codex (GPT-6). MIT license.
Arithmetic in Persistence after deletion at any active point.
The combinatorial hypotheses come from the written proof.
The variable beta2 represents twice the saving, which can be a half-integer.
-/
import Std

namespace AnyPoint

theorem pairedDegree (n k h : Int) (lo : 3 ≤ n)
    (edges : n ≤ k + h + 1) (bound : k ≤ h) :
    1 ≤ h ∧ n ≤ 2*h + 1 ∧ (h = 1 → n = 3 ∧ k = 1) := by
  omega

theorem freeDegree (n k h : Int) (lo : 4 ≤ n)
    (edges : n ≤ k + h) (matching : 2*k ≤ n) :
    2 ≤ h ∧ n ≤ 2*h ∧ (h = 2 → n = 4 ∧ k = 2) := by
  omega

theorem freeThree (n k : Int) (lo : 4 ≤ n)
    (edges : n ≤ k + 3) (free : 2*k + 1 ≤ n)
    (smallOrder : n = 5 → 3*n ≤ 2*(k+3)) :
    n = 4 ∧ k = 1 := by
  omega

theorem twoColours (d b x y ell t2 t3 beta2 : Int)
    (low : 2*d ≤ ell+x) (free : 2*b ≤ 2*t2+t3+y)
    (selection : ell+2*t2+t3 ≤ beta2) (nt2 : 0 ≤ t2) (nt3 : 0 ≤ t3) :
    2*d+2*b ≤ beta2+x+y ∧ 2*d ≤ beta2+x := by
  omega

theorem marks (h : Int) (large : 3 ≤ h) : h-1 ≤ 2*(h-2) := by
  omega

theorem boundOne (d b x y s e p alpha beta2 tau : Int)
    (sum : 3*s = 2*d+2*b+x+y)
    (pack : d+s ≤ p+e)
    (cost : 2*tau+e+beta2 = 2*(3*d+b+s))
    (independent : 2*alpha ≤ beta2)
    (order : 6*d+2*b ≤ 12*alpha+x+y)
    (colours : 2*d+2*b ≤ beta2+x+y) :
    62*tau+2*b ≤ 110*p+79*e := by
  omega

theorem boundTwo (d b x y s e p alpha beta2 tau : Int)
    (sum : 3*s = 2*d+2*b+x+y)
    (cost : 2*tau+e+beta2 = 2*(3*d+b+s))
    (order : 6*d+2*b ≤ 12*alpha+x+y)
    (colours : 2*d+2*b ≤ beta2+x+y)
    (lowPaid : 2*d ≤ beta2+x)
    (lowIndependent : 2*d ≤ 3*alpha+x)
    (marked : 2*e ≤ x+2*y)
    (full : 2*p+1 ≤ tau)
    (deletion : 2*(d+s-e)+1 ≤ 3*d+b-alpha+e) :
    12*p+24 ≤ 43*e := by
  omega

theorem persistence (tau b p e r : Int)
    (nb : 0 ≤ b) (np : 0 ≤ p) (strict : 2*p < tau)
    (cost : 62*tau+2*b ≤ 110*p+79*e)
    (residual : e ≤ r) :
    14*p+62 ≤ 79*r ∧ 0 < r := by
  omega

theorem stronger (p e r : Int) (lower : 12*p+24 ≤ 43*e)
    (residual : e ≤ r) : 12*p+24 ≤ 43*r := by
  omega

#print axioms pairedDegree
#print axioms freeDegree
#print axioms freeThree
#print axioms twoColours
#print axioms marks
#print axioms boundOne
#print axioms boundTwo
#print axioms persistence
#print axioms stronger

end AnyPoint
