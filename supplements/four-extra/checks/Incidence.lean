/-
Javi Lopez, with OpenAI Codex (GPT-6). MIT license.
Finite incidence obstructions in Sections 11 and 12, and two counts.
The geometric hypotheses are supplied by the written argument.
-/
import Std.Tactic.BVDecide

namespace PackingExcess
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

abbrev Rows := BitVec 7
abbrev F := BitVec 5

def one {n : Nat} (a : BitVec n) : Bool :=
  a != 0 && (a &&& (a - 1)) == 0

def upToOne {n : Nat} (a : BitVec n) : Bool :=
  (a &&& (a - 1)) == 0

def two {n : Nat} (a : BitVec n) : Bool := one (a &&& (a - 1))

-- S records rows containing x. Each line contains three rows, two using x.
def good (S L : Rows) : Bool := two (L &&& S) && one (L &&& ~~~S)
def meet (S L M : Rows) : Bool :=
  one (L &&& M) && ((L &&& M) &&& S) == (L &&& M)

theorem noFour (S a b c d : Rows)
    (lines : good S a && good S b && good S c && good S d)
    (pairs : meet S a b && meet S a c && meet S a d &&
             meet S b c && meet S b d && meet S c d) : False := by
  simp only [good, meet, two, one] at *
  bv_decide

-- All masks below are restricted to the five points of row f.
-- At support Q_i, q = Q_i ∩ f. The two rows a,b split q evenly.
def splitAt (q a b : F) : Bool :=
  two (q &&& a) && two (q &&& b) && (q &&& (a ^^^ b)) == q

-- X is the intersection of f with the support of the transversal a,b,c.
-- Each point of X appears twice on this transversal.
-- Each row has at most one point of f outside X.
-- For each i, the common part of the two supports lies in their shared row.
def transversal (X a b c : F) : Bool :=
  ((X &&& ((a &&& b) ||| (a &&& c) ||| (b &&& c))) == X) &&
  (X &&& a &&& b &&& c) == 0 &&
  upToOne (a &&& ~~~X) && upToOne (b &&& ~~~X) && upToOne (c &&& ~~~X) &&
  (X &&& 30 &&& ~~~a) == 0 && (X &&& 29 &&& ~~~b) == 0 &&
  (X &&& 27 &&& ~~~c) == 0

theorem disjoint (A B a b c d e f : F)
    (p : splitAt 30 a d && splitAt 29 b e && splitAt 27 c f)
    (t : transversal A a b c && transversal B d e f) : False := by
  simp only [splitAt, transversal, upToOne, two, one] at *
  bv_decide

theorem candidateCounts (b o c a l : Nat)
    (many : b ≥ 20) (inject : c ≥ b) (outside : o ≤ b) (upper : o ≤ a)
    (used : 10*(b-o)+4*o ≤ l) :
    c ≥ 20 ∧ l ≥ 80 ∧ l+6*a ≥ 200 := by
  omega

theorem higherCounts (k m d b w : Nat)
    (rank : 5 ≤ k) (packing : m = b+d) (large : m ≥ 24)
    (lo : 2 ≤ d) (hi : d ≤ 4) (ext : w ≤ 6) :
    5*(k-1-(k+2)/2) ≥ k-1 ∧ b > 5*(w-d) := by
  omega

#print axioms noFour
#print axioms disjoint
#print axioms candidateCounts
#print axioms higherCounts

end PackingExcess
