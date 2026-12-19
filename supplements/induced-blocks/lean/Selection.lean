import Std.Tactic.BVDecide

/- Copyright (c) 2026 Javi Lopez. MIT license. With OpenAI Codex (GPT-6). -/

/- Symbolic proof of the selection lemma, independent of the Python enumeration.
   Owner labels are 0,...,n-1. Label i for a tip denotes the outside point x_i.
   Fresh tips have labels 4,...,31. An absent support has label below 4.
   Repeating an option represents a short list. A fifth bit leaves room
   for all outside points of the lists and the potential support obstructions.
   This file uses the native certificate checker of bv_decide. -/

namespace InducedBlocks

abbrev Label := BitVec 5

structure OptionRow where
  drop : Label
  tip : Label

structure Menu where
  l : OptionRow
  r : OptionRow

def fresh (y : Label) : Bool := 4 ≤ y

def proper (n i : Label) (P : OptionRow) : Bool :=
  P.drop < 4 && P.drop != i && P.tip != i && P.tip != P.drop &&
  (P.tip < n || fresh P.tip)

def valid (n i : Label) (U : Menu) : Bool :=
  proper n i U.l && proper n i U.r &&
  ((U.l.drop == U.r.drop && U.l.tip != U.r.tip) ||
   (U.l.drop != U.r.drop && U.l.tip == U.r.tip) ||
   (U.l.drop == U.r.drop && U.l.tip == U.r.tip &&
      n ≤ U.l.drop && fresh U.l.tip))

def contains (U : Menu) (h z : Label) : Bool :=
  (U.l.drop == h && U.l.tip == z) || (U.r.drop == h && U.r.tip == z)

def fixedTip (n h z : Label) (U : Menu) : Bool :=
  h < n && U.l.drop != U.r.drop && U.l.tip == z && U.r.tip == z

def oneOf3 (x a b c : Label) : Bool := x == a || x == b || x == c

def danger (a b k z : Label) (H : Menu) : Bool :=
  H.l.drop == k && H.r.drop == k &&
  oneOf3 H.l.tip a b z && oneOf3 H.r.tip a b z

def acceptable (A : Menu) (P : OptionRow → Bool) : Bool := P A.l || P A.r

set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

def keeps (i : Label) (p : OptionRow) (k : Label) : Bool :=
  k != i && k != p.drop

def atLeastTwo (a b c d : Bool) : Bool :=
  (a && (b || c || d)) || (b && (c || d)) || (c && d)

def atLeastThree (a b c d e : Bool) : Bool :=
  (a && atLeastTwo b c d e) || (b && atLeastTwo c d e false) || (c && d && e)

-- Count the common inside points and then the common outside points.
def touch (i j : Label) (p q : OptionRow) : Bool :=
  let same := fun k => keeps i p k && keeps j q k
  atLeastThree (same 0) (same 1) (same 2) (same 3) false ||
  (atLeastTwo (same 0) (same 1) (same 2) (same 3) &&
    (p.tip == j || q.tip == i || p.tip == q.tip)) ||
  ((same 0 || same 1 || same 2 || same 3) && p.tip == j && q.tip == i)

abbrev Mask := BitVec 5

-- Each bit corresponds to omitting that point of a five-set.
-- The support and row constraints exclude intersections of size four.
def survivors (a b c d e : Bool) : Mask :=
  if atLeastThree a b c d e then
    (if a then 1 else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) |||
    (if d then 8 else 0) ||| (if e then 16 else 0)
  else 31

-- Order the support as a,b,x_a,x_b,z.
def trace2 (a b z i : Label) (p : OptionRow) : Mask :=
  survivors (keeps i p a) (keeps i p b) (i == a || p.tip == a)
    (i == b || p.tip == b) (p.tip == z)

-- Order the support as 0,1,2,x,y. The contact from T has mask 7.
def trace3 (x y i : Label) (p : OptionRow) : Mask :=
  survivors (keeps i p 0) (keeps i p 1) (keeps i p 2) (p.tip == x) (p.tip == y)

def tripleAllowed (A : Menu) (x y : Label) : Bool :=
  !(A.l.drop == 3 && A.r.drop == 3 &&
   (A.l.tip == x || A.l.tip == y) && (A.r.tip == x || A.r.tip == y))


/- A crossing top has one further option. -/
def opt (n : Label) (A : Menu) : OptionRow :=
  ⟨if A.l.drop != A.r.drop && A.l.tip < n then A.l.tip else A.l.drop, A.l.tip⟩

def agree (n : Label) (A : Menu) (P : OptionRow → Bool) : Bool :=
  P A.l || P A.r || P (opt n A)

-- This is the cross-tip rule for n = 3 and the missing owner 3.
def crossing (A B : Menu) (b : Label) : Bool :=
  !contains A 3 b || (B.l.drop == 3 && B.r.drop == 3)

-- Here z is fresh. A common drop h with tip z forces a top at h.
def freshRule (n h z : Label) (A B H : Menu) : Bool :=
  !contains A h z || !contains B h z || fixedTip n h z H

def pair3 (a b c z : Label) (A B C : Menu) : Bool :=
  !fresh z || (freshRule 3 c z A B C &&
    (!contains A 3 z || !contains B 3 z) &&
    crossing A B b && crossing B A a)

def pair4 (a b c d z : Label) (A B C D : Menu) : Bool :=
  !fresh z || (freshRule 4 c z A B C && freshRule 4 d z A B D &&
   !danger a b d z C && !danger a b c z D)

def disjoint (z w : Label) : Bool := !fresh z || z != w

-- Mutual crossing tops at a,b and two books with the same fresh tips.
def exceptionAt (a b c d z : Label) (A B C D : Menu) : Bool :=
  fresh z && fixedTip 4 a b A && fixedTip 4 b a B &&
  C.l.drop == d && C.r.drop == d && D.l.drop == c && D.r.drop == c &&
  fresh C.l.tip && fresh C.r.tip && (z == C.l.tip || z == C.r.tip) &&
  (C.l.tip == D.l.tip || C.l.tip == D.r.tip) &&
  (C.r.tip == D.l.tip || C.r.tip == D.r.tip)

def test3 (a b c z : Label) (p q r : OptionRow) : Bool :=
  !fresh z || (trace2 a b z a p &&& trace2 a b z b q &&& trace2 a b z c r != 0)

def test4 (a b c d z : Label) (p q r s : OptionRow) : Bool :=
  !fresh z || (trace2 a b z a p &&& trace2 a b z b q &&&
    trace2 a b z c r &&& trace2 a b z d s != 0)
theorem select2 (A B : Menu) (hA : valid 2 0 A) (hB : valid 2 1 B) :
    acceptable A (fun p => acceptable B (fun q => !touch 0 1 p q)) := by
  simp only [acceptable, touch, keeps, atLeastTwo, atLeastThree, valid, proper, fresh] at *
  bv_decide


-- A potential support at each pair of indices and one at the full triple.
structure Layout3 where
  z01 : Label
  z02 : Label
  z12 : Label
  x : Label
  y : Label

def fits3 (L : Layout3) (A B C : Menu) : Bool :=
  disjoint L.z01 L.z02 &&
  disjoint L.z01 L.z12 &&
  disjoint L.z02 L.z12 &&
  pair3 0 1 2 L.z01 A B C &&
  pair3 0 2 1 L.z02 A C B &&
  pair3 1 2 0 L.z12 B C A &&
  (!fresh L.x || (fresh L.y &&
    L.x != L.y &&
    tripleAllowed A L.x L.y &&
    tripleAllowed B L.x L.y &&
    tripleAllowed C L.x L.y &&
    disjoint L.z01 L.x &&
    disjoint L.z01 L.y &&
    disjoint L.z02 L.x &&
    disjoint L.z02 L.y &&
    disjoint L.z12 L.x &&
    disjoint L.z12 L.y))

def good3 (L : Layout3) (p q r : OptionRow) : Bool :=
  !touch 0 1 p q &&
  !touch 0 2 p r &&
  !touch 1 2 q r &&
  test3 0 1 2 L.z01 p q r &&
  test3 0 2 1 L.z02 p r q &&
  test3 1 2 0 L.z12 q r p &&
  (!fresh L.x || (7 &&& trace3 L.x L.y 0 p &&& trace3 L.x L.y 1 q &&&
    trace3 L.x L.y 2 r != 0))

theorem select3 (L : Layout3) (A B C : Menu)
    (hA : valid 3 0 A) (hB : valid 3 1 B) (hC : valid 3 2 C)
    (hl : fits3 L A B C) :
    agree 3 A (fun p => agree 3 B (fun q => agree 3 C (fun r => good3 L p q r))) := by
  simp only [valid, proper, fits3, pair3, freshRule, fixedTip, contains, disjoint,
    tripleAllowed, crossing, trace3, fresh, agree, opt, good3, test3,
    trace2, survivors, atLeastThree, atLeastTwo, keeps, touch] at *
  bv_decide (config := { timeout := 90, maxSteps := 5000000 })

#print axioms select2
#print axioms select3

-- For four owners, a potential support at each pair of indices.
structure Layout4 where
  z01 : Label
  z02 : Label
  z03 : Label
  z12 : Label
  z13 : Label
  z23 : Label

-- Supports using pairs with a common index cannot use the same fresh label.
def fits4 (L : Layout4) (A B C D : Menu) : Bool :=
  disjoint L.z01 L.z02 &&
  disjoint L.z01 L.z03 &&
  disjoint L.z01 L.z12 &&
  disjoint L.z01 L.z13 &&
  disjoint L.z02 L.z03 &&
  disjoint L.z02 L.z12 &&
  disjoint L.z02 L.z23 &&
  disjoint L.z03 L.z13 &&
  disjoint L.z03 L.z23 &&
  disjoint L.z12 L.z13 &&
  disjoint L.z12 L.z23 &&
  disjoint L.z13 L.z23 &&
  pair4 0 1 2 3 L.z01 A B C D &&
  pair4 0 2 1 3 L.z02 A C B D &&
  pair4 0 3 1 2 L.z03 A D B C &&
  pair4 1 2 0 3 L.z12 B C A D &&
  pair4 1 3 0 2 L.z13 B D A C &&
  pair4 2 3 0 1 L.z23 C D A B

def exception (L : Layout4) (A B C D : Menu) : Bool :=
  exceptionAt 0 1 2 3 L.z01 A B C D ||
  exceptionAt 0 2 1 3 L.z02 A C B D ||
  exceptionAt 0 3 1 2 L.z03 A D B C ||
  exceptionAt 1 2 0 3 L.z12 B C A D ||
  exceptionAt 1 3 0 2 L.z13 B D A C ||
  exceptionAt 2 3 0 1 L.z23 C D A B

def good4 (L : Layout4) (p q r s : OptionRow) : Bool :=
  !touch 0 1 p q &&
  !touch 0 2 p r &&
  !touch 0 3 p s &&
  !touch 1 2 q r &&
  !touch 1 3 q s &&
  !touch 2 3 r s &&
  test4 0 1 2 3 L.z01 p q r s &&
  test4 0 2 1 3 L.z02 p r q s &&
  test4 0 3 1 2 L.z03 p s q r &&
  test4 1 2 0 3 L.z12 q r p s &&
  test4 1 3 0 2 L.z13 q s p r &&
  test4 2 3 0 1 L.z23 r s p q

theorem select4 (L : Layout4) (A B C D : Menu)
    (hA : valid 4 0 A) (hB : valid 4 1 B) (hC : valid 4 2 C) (hD : valid 4 3 D)
    (hl : fits4 L A B C D) :
    (exception L A B C D ||
     agree 4 A (fun p => agree 4 B (fun q => agree 4 C (fun r => agree 4 D (fun s => good4 L p q r s))))) := by
  simp only [valid, proper, fits4, pair4, freshRule, fixedTip, contains, disjoint,
    exception, exceptionAt, danger, oneOf3, fresh, agree, opt, good4, test4,
    trace2, survivors, atLeastThree, atLeastTwo, keeps, touch] at *
  bv_decide (config := { timeout := 90, maxSteps := 5000000 })

#print axioms select4
end InducedBlocks
