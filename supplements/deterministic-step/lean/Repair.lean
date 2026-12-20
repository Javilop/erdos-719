/-
  One private step and face covers from rank five.
  Javi Lopez, with OpenAI Codex (GPT-6). Lean 4.34.1.
  Independent finite control of the repair at a type B position.
  After deleting common points, let R = 012 and v = 0. The points
  a,A,b,B,e,g,w have indices 3,4,5,6,7,8,9. Point 10 is fresh.
  Every mask is a subset of 11 points. The rank is 5.
-/
import Init

namespace WideRepair
abbrev Row := BitVec 11
def labels : List Row := (List.range 11).map (fun i => (1 : Row) <<< i)
def bits (X : Row) := labels.filter (fun y => (X &&& y) != 0)
def edits (X : Row) : List Row :=
  (bits X).flatMap (fun x => (bits (~~~X)).map (fun y => X ^^^ x ^^^ y))
def touches (X Y : Row) : Bool := (X &&& Y).cpop ≥ 4#11
def away (X : Row) (L : List Row) := L.all (fun Y => !(touches X Y))
def isRow (X : Row) := X.cpop == 5#11

def R : Row := 7
def v : Row := 1
def a : Row := 8
def A : Row := 16
def b : Row := 32
def B : Row := 64
def e : Row := 128
def g : Row := 256
def w : Row := 512
def S : Row := R ^^^ v ^^^ g
def H : Row := R ||| b
def T : Row := R ||| a ||| A
def U : Row := H ||| A
def P : Row := H ||| e
def V : Row := R ||| B ||| a
def Q : Row := R ||| B ||| e
def W : Row := S ||| b ||| w
def Y : Row := S ||| b ||| e
def M : Row := S ||| a ||| A
def O (α : Row) := S ||| e ||| α
def K : Row := H ||| w
def K' : Row := H ||| g
def L : Row := S ||| b ||| A
def alt : Row := H ^^^ v ^^^ w ^^^ e

def delta (X D C : Row) : Bool :=
  ((T &&& ~~~X) == D) && ((X &&& ~~~T) == C)

def eligibility (α : Row) : Bool :=
  [U,P,V,Q,W,Y,M,O α,T,K,K',L,alt].all isRow &&
  away U [V,W,M] && away V [W,M] && away W [M] &&
  touches P U && away P [V,W,M] &&
  touches Q V && away Q [U,W,M] &&
  touches Y W && away Y [U,V,M] &&
  touches (O α) M && away (O α) [U,V,W] &&
  touches P Q && touches P Y && touches (O α) Y &&
  touches L M && touches L W && touches L U &&
  away T [P,Q,Y,O α,W] && touches T U && touches T V && touches T M &&
  touches K U && touches K W && away K [V,M,Y,T,O α,Q] &&
  delta K (a ||| A) (b ||| w)

def succeeds (α gain helper : Row) : Bool :=
  isRow gain && isRow helper && away gain [helper,T,Q,O α,V,M] &&
  away helper [T,Q,O α,U,V] && touches gain W && touches gain U && touches helper W

def privateAtHelper (Z : Row) : Bool :=
  touches Z W && away Z [U,V,M] && touches Z Y && Z != W

def ordinary (Z : Row) : Bool :=
  let book := labels.any (fun r =>
    delta Z (a ||| A ||| v) (b ||| g ||| r) &&
    Z == (S ||| b ||| r))
  let top := (bits (R ^^^ v)).any (fun r =>
    delta Z (a ||| A ||| v ||| r) (b ||| g ||| w ||| e) &&
    Z == (W ^^^ r ^^^ e))
  book || top

def extraPrivate (α Z : Row) : Bool :=
  if privateAtHelper Z && !(touches (O α) Z) then
    if touches Z K then
      Z == alt && touches Z P && succeeds α K' Z &&
        delta K' (a ||| A) (b ||| g) &&
        delta Z (a ||| A ||| v) (b ||| w ||| e)
    else ordinary Z && succeeds α K Z
  else true

def forcedByAlt (Z : Row) : Bool :=
  if touches W Z && away Z [V,M,alt] then Z == K' else true

def gainAtHelper (α Z : Row) : Bool :=
  if touches M Z && away Z [U,V,O α] then
    let β := a ^^^ A ^^^ α
    succeeds α K Z &&
      [b,w].any (fun γ =>
        !(β == A && γ == b) && Z == (S ||| β ||| γ) &&
        delta Z (α ||| v) (g ||| γ))
  else true

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem starting : (edits U).length = 30 ∧ (edits W).length = 30 ∧
    [a,A].all eligibility = true := by
  decide +kernel

theorem repaired : [a,A].all (fun α => (edits W).all (extraPrivate α)) = true := by
  decide +kernel

theorem alternate_gain : (edits U).all forcedByAlt = true ∧ K' ∈ edits U ∧
    away K' [alt,V,M] = true ∧ touches K' W = true := by
  decide +kernel

theorem after_loss : [a,A].all (fun α => (edits W).all (gainAtHelper α)) = true := by
  decide +kernel

/-- There are genuine local cases in which the first gain touches
    the surviving alternative. There are also local loss candidates. -/
theorem controls : (privateAtHelper alt && touches K alt) = true ∧
    [a,A].all (fun α => !(touches (O α) alt) &&
      (edits W).any (fun Z => touches M Z && away Z [U,V,O α])) = true := by
  decide +kernel
end WideRepair

#print axioms WideRepair.starting
#print axioms WideRepair.repaired
#print axioms WideRepair.alternate_gain
#print axioms WideRepair.after_loss
#print axioms WideRepair.controls
