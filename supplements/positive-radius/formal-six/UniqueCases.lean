module

public import UniquePrices
import all PrivateDirections

/-! Seven explicit sheets and all alternative prices. The states are selected tests, so no connectivity assertion about omitted states is required. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

open _root_.PrivateCover.Full.Finite

variable {X : Chart α} {T : Board} {L W V : List ℕ} {a₁ a₂ m₁ m₂ b₁ j₁ j₂ : ℕ}

variable {Y : Scene 4 F M} {D' : Sheet} {G H' : Pose} {j' : Slot} {i' : Entry α}

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def single1 : Sheet :=
  ⟨isoBoard,[],31,[
    [(30,29)]]⟩

theorem single1Accepted : accepted single1 = true := by
  decide +kernel

theorem single1Price0 :
    priceCheck single1 [(12,3),(20,3),(24,3)] [28] 2 = true := by
  decide +kernel

def aCycle : Sheet :=
  ⟨pairABoard,[53],63,[
    [(29,53),(58,51)],
    [(30,29),(51,53)],
    [(53,29),(58,30)],
    [(30,58),(53,51)]]⟩

theorem aCycleAccepted : accepted aCycle = true := by
  decide +kernel

theorem aCyclePrice0 :
    priceCheck aCycle [] [13,26,49] 0 = true := by
  decide +kernel

def aGrid : Sheet :=
  ⟨pairABoard,[57,23],63,[
    [(29,23),(58,51)],
    [(30,29),(51,57)],
    [(30,23),(57,51)],
    [(23,30),(57,58)]]⟩

theorem aGridAccepted : accepted aGrid = true := by
  decide +kernel

theorem aGridPrice0 :
    priceCheck aGrid [(17,36),(18,36),(24,36)] [19,25,26] 1 = true := by
  decide +kernel

theorem aGridPrice1 :
    priceCheck aGrid [(18,36),(24,36)] [21,26,49] 1 = true := by
  decide +kernel

theorem aGridPrice2 :
    priceCheck aGrid [(17,36),(24,36)] [22,25,50] 1 = true := by
  decide +kernel

theorem aGridPrice3 :
    priceCheck aGrid [(17,36),(18,36)] [19,28,56] 1 = true := by
  decide +kernel

def bCycle : Sheet :=
  ⟨pairBBoard,[89],127,[
    [(29,89),(58,120)],
    [(30,29),(120,89)],
    [(58,30),(89,29)],
    [(30,58),(89,120)]]⟩

theorem bCycleAccepted : accepted bCycle = true := by
  decide +kernel

theorem bCyclePrice0 :
    priceCheck bCycle [(24,3)] [28,56,88] 1 = true := by
  decide +kernel

theorem bCyclePrice1 :
    priceCheck bCycle [(24,36)] [25,26,88] 1 = true := by
  decide +kernel

def bGrid : Sheet :=
  ⟨pairBBoard,[92,57],127,[
    [(30,29),(120,57)],
    [(30,92),(57,120)],
    [(57,58),(92,30)],
    [(58,57),(92,29)]]⟩

theorem bGridAccepted : accepted bGrid = true := by
  decide +kernel

theorem bGridPrice0 :
    priceCheck bGrid [(24,3),(24,65),(24,66)] [28,56] 4 = true := by
  decide +kernel

def path3 : Sheet :=
  ⟨mixedBoard,[92,60,23,85,53,54,27,57],127,[
    [(29,53),(58,51),(86,116)],
    [(30,29),(51,57),(116,85)],
    [(30,54),(57,51),(85,116)],
    [(30,60),(51,57),(85,116)],
    [(54,30),(57,27),(85,92)],
    [(30,23),(57,51),(116,85)],
    [(23,30),(57,58),(116,92)]]⟩

theorem path3Accepted : accepted path3 = true := by
  decide +kernel

theorem path3Price0 :
    priceCheck path3 [] [19,21,22,56,84] 0 = true := by
  decide +kernel

def aTriangle : Sheet :=
  ⟨threeABoard,[57,89,23,83,15,43],127,[
    [(29,23),(58,51),(75,83)],
    [(29,15),(58,43),(83,75)],
    [(29,30),(43,58),(83,90)],
    [(30,29),(43,57),(83,89)],
    [(30,15),(57,43),(83,75)],
    [(30,23),(43,51),(89,83)],
    [(30,23),(57,51),(75,83)],
    [(23,30),(43,58),(89,90)],
    [(23,30),(57,58),(75,90)],
    [(23,15),(58,43),(89,75)],
    [(29,23),(43,51),(90,83)]]⟩

theorem aTriangleAccepted : accepted aTriangle = true := by
  decide +kernel

theorem aTrianglePrice0 :
    priceCheck aTriangle [] [11,19,25,26] 0 = true := by
  decide +kernel

end PrivateCover.Full.Unique
