import Std.Tactic.BVDecide

/-!
A normalized list-selection step for four-sets.
Javi Lopez, with OpenAI Codex. MIT licence.

The three bits at a position encode the three possible omitted points of
the centre. A forbidden mask on a pair has at most one bit. A fourth dummy
position may be introduced using a full list and no forbidden colours.
-/

namespace MultiplicityBalance

abbrev Color := BitVec 3

def dropOne {w : Nat} (x : BitVec w) : BitVec w := x &&& (x - 1)

def atMostOne (x : Color) : Bool := dropOne x == 0

def fewMissing (a b c d : Color) : Bool :=
  let holes := ~~~(a ++ b ++ c ++ d)
  dropOne (dropOne holes) == 0

def someColor (p : Color → Bool) : Bool := p 1 || p 2 || p 4

def legal (a b c d ab ac ad bc bd cd i j k l : Color) : Bool :=
  ((i &&& a) != 0) && ((j &&& b) != 0) &&
  ((k &&& c) != 0) && ((l &&& d) != 0) &&
  (i &&& j &&& ab == 0) && (i &&& k &&& ac == 0) &&
  (i &&& l &&& ad == 0) && (j &&& k &&& bc == 0) &&
  (j &&& l &&& bd == 0) && (k &&& l &&& cd == 0)

def succeeds (a b c d ab ac ad bc bd cd : Color) : Bool :=
  someColor fun i => someColor fun j => someColor fun k => someColor fun l =>
    legal a b c d ab ac ad bc bd cd i j k l

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem alternatives (a b c d ab ac ad bc bd cd : Color)
    (miss : fewMissing a b c d)
    (h₁ : atMostOne ab) (h₂ : atMostOne ac) (h₃ : atMostOne ad)
    (h₄ : atMostOne bc) (h₅ : atMostOne bd) (h₆ : atMostOne cd) :
    succeeds a b c d ab ac ad bc bd cd := by
  unfold succeeds someColor legal
  unfold fewMissing atMostOne dropOne at *
  bv_decide

#print axioms alternatives

/- A list of length two contributes 1, a singleton 3 and an empty list 4.
   The input is an effective veto when it meets both endpoint lists. -/
def price (l : Color) : BitVec 5 :=
  if l == 0 then 4 else if atMostOne l then 3 else if l == 7 then 0 else 1

def effective (a b ab : Color) : Bool := (a &&& b &&& ab) != 0

def fromOne (a b ab : Color) : BitVec 4 :=
  if atMostOne a && effective a b ab then 1 else 0

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem lowFace (a b c ab ac bc : Color)
    (pa : a != 0) (pb : b != 0) (pc : c != 0)
    (h₁ : atMostOne ab) (h₂ : atMostOne ac) (h₃ : atMostOne bc)
    (failed : succeeds a b c 7 ab ac 0 bc 0 0 = false) :
    fromOne a b ab + fromOne a c ac + fromOne b a ab +
      fromOne b c bc + fromOne c a ac + fromOne c b bc ≥ 2 := by
  unfold succeeds someColor legal at failed
  unfold fromOne effective atMostOne dropOne at *
  bv_decide

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem highFace (a b c d ab ac ad bc bd cd : Color)
    (h₁ : atMostOne ab) (h₂ : atMostOne ac) (h₃ : atMostOne ad)
    (h₄ : atMostOne bc) (h₅ : atMostOne bd) (h₆ : atMostOne cd)
    (failed : succeeds a b c d ab ac ad bc bd cd = false) :
    let total := price a + price b + price c + price d
    total ≥ 4 ∧
    (total = 4 → price a = 1 →
      effective a b ab ∧ effective a c ac ∧ effective a d ad) := by
  dsimp only
  unfold succeeds someColor legal at failed
  unfold effective price atMostOne dropOne at *
  bv_decide

#print axioms lowFace
#print axioms highFace
end MultiplicityBalance
