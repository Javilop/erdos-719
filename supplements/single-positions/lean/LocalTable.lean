/-
  Finite intersection checks for Sections 6--7 of
  "Expansion and reciprocal contacts in products of four-sets".
  Javi Lopez, with OpenAI Codex (GPT-6). Lean 4.34.1, Standard Library.

  For a row represented by a bit vector, bit k is one iff the row
  contains point k. In the first table use the order i,j,u,v,w,p,q,z,
  where p and q denote u' and v' respectively. Bit vectors are written in
  decimal. The eighth coordinate stands for an extra point. There can be
  at most one extra point in a witness for two avoiding rows. Each end
  uses at least three points from its row. Two different extra points
  would leave at most two shared points between the ends.
-/
import Std

namespace Products.LocalTable

abbrev Row := BitVec 8
def touches (a b : Row) : Bool := (a &&& b).cpop ≥ 3#8
def group (a b : Row) : Bool :=
  a.cpop == 4#8 && b.cpop == 4#8 && (a &&& b).cpop == 3#8
def shape (a b h tips : Row) : Bool :=
  group a b && (a &&& b) == h && (a ^^^ b) == tips

def clean (a : Row) : Bool :=
  !(touches a 39 || touches a 75 || touches a 29 || touches a 30)
def avoidsWhole (a b r : Row) : Bool := !(touches a r && touches b r)
def witnesses (a b x y : Row) : Bool :=
  (touches a x && touches b y) || (touches a y && touches b x)
def cross (a b : Row) : Bool :=
  group a b && clean a && clean b &&
  avoidsWhole a b 46 && avoidsWhole a b 53 &&
  avoidsWhole a b 90 && avoidsWhole a b 77 &&
  (witnesses a b 46 90 || witnesses a b 46 77 ||
   witnesses a b 53 90 || witnesses a b 53 77)
def table (a b : Row) : Bool :=
  shape a b 140 96 ||                 -- u v z, p q
  shape a b 104 20 ||                 -- v p q, u w
  shape a b 100 24 ||                 -- u p q, v w
  shape a b 112 3 ||                  -- w p q, i j
  shape a b 112 9 ||                  -- w p q, i v
  shape a b 112 6 ||                  -- w p q, u j
  shape a b 112 12                    -- w p q, u v


set_option maxHeartbeats 1500000

def cleanEnds : List Row := [108, 170, 172, 113, 116, 177, 180, 114, 120, 210, 216, 197, 204]

theorem candidate :
    ∀ a : Row, a.cpop = 4#8 → clean a = true →
    (touches a 46 || touches a 53 || touches a 90 || touches a 77) = true →
    a ∈ cleanEnds := by decide +kernel

def test (a b : Row) : Bool :=
  !cross a b || (table a b &&
    ((witnesses a b 46 53 || witnesses a b 90 77) ==
    (shape a b 104 20 || shape a b 100 24)))

theorem exhaustive : cleanEnds.all (fun a => cleanEnds.all (test a)) = true := by
   decide +kernel

theorem seven (a b : Row) (h : cross a b = true) :
    table a b = true ∧
    (witnesses a b 46 53 || witnesses a b 90 77) =
    (shape a b 104 20 || shape a b 100 24) := by
  have ha : a ∈ cleanEnds := by
    simp [cross, group, witnesses] at h
    apply candidate
    all_goals simp_all <;> grind
  have hb : b ∈ cleanEnds := by
    simp [cross, group, witnesses] at h
    apply candidate
    all_goals simp_all <;> grind
  have e : test a b = true :=
    List.all_eq_true.mp (List.all_eq_true.mp exhaustive a ha) b hb
  simpa [test, h] using e

#print axioms seven

/-- Each of the seven possibilities actually occurs. -/
theorem examples :
    (cross 172 204 && cross 108 120 && cross 108 116 &&
     cross 113 114 && cross 113 120 && cross 116 114 && cross 116 120) = true := by
  decide +kernel

/-- First table, order i,j,u,v,w,p,q,z. The single is i j u v.
    The two assigned rows are j u v w and i u v p.
    The potential extra coordinate is q or z. -/
def simple (a b : Row) : Bool :=
  group a b && !(touches a 15) && !(touches b 15) &&
  avoidsWhole a b 30 && avoidsWhole a b 45 && witnesses a b 30 45

def firstEnds : List Row := [54, 58, 60, 86, 90, 92, 150, 154, 156,
                             53, 57, 101, 105, 108, 165, 169, 172]
theorem firstCandidate :
    ∀ a : Row, a.cpop = 4#8 → touches a 15 = false →
    (touches a 30 || touches a 45) = true →
    a ∈ firstEnds := by decide +kernel

def firstTable (a b : Row) : Bool :=
  shape a b 76 48 || shape a b 140 48 ||
  shape a b 52 3 || shape a b 56 3

theorem firstExhaustive : firstEnds.all (fun a =>
    firstEnds.all (fun b => !simple a b || firstTable a b)) = true := by
  decide +kernel

theorem first (a b : Row) (h : simple a b = true) :
    firstTable a b = true := by
  have ha : a ∈ firstEnds := by
    simp [simple, group, witnesses] at h
    apply firstCandidate
    all_goals simp_all <;> grind
  have hb : b ∈ firstEnds := by
    simp [simple, group, witnesses] at h
    apply firstCandidate
    all_goals simp_all <;> grind
  have e : (!simple a b || firstTable a b) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp firstExhaustive a ha) b hb
  simpa [h] using e

/-- A bit marks the direction assigned to the next single in cyclic order.
    One of the three adjacent pairs takes opposite directions. -/
theorem directions (x y z : Bool) :
    (x != !y || y != !z || z != !x) = true := by decide +revert

#print axioms examples
#print axioms first
#print axioms directions

end Products.LocalTable
