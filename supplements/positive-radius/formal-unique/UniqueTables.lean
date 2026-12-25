module

public import UniqueTree
import all PrivateDirections

/-! Canonical boards, exact local consequences and explicit proof trees for the universal hypothesis. -/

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


set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def exactAB (y z : List ℕ) (r : Cert) :=
  let u := mainMask 2 y
  let h := y.getD 0 0
  let c := z.getD 0 0
  let a := z.getD 1 0
  (cardA u 4 8 16).id == (cardB u h c a).id ||
    (h == 8 && a == 16) || check (abBoard u h c a) [] r

def exactBB (y z : List ℕ) (r : Cert) :=
  let u := mainMask 1 y
  let h := y.getD 0 0
  let c := z.getD 0 0
  let a := z.getD 1 0
  (cardB u 4 8 16).id == (cardB u h c a).id || check (bbBoard u h c a)
    (if h == 4 || c == 8 then [[u ^^^ 1 ^^^ 16,u ^^^ 4 ^^^ 8]] else []) r

def certAB : List Cert := [
  (.step [46,51] 204 [(77,(.step [58,204] 45 [(39,(.over [39,58] 77 78 204)),(53,(.over [53,58] 77 78 204))])),(141,(.step [46,141] 51 [(53,(.over [53,58] 78 141 204)),(57,(.over [78,141] 51 57 58))]))]),
  (.step [46,92] 51 [(53,(.step [46,53] 92 [(77,(.over [53,58] 77 78 92))])),(57,(.step [57,92] 46 [(39,(.step [57,78] 39 []))]))]),
  (.step [30,45] 51 []),
  (.step [13,74] 19 []),
  .goal,
  .goal,
  (.step [14,19] 196 [(69,(.step [19,69] 14 [(140,(.step [26,69] 140 []))])),(133,(.step [14,133] 19 [(25,(.over [70,133] 19 25 26))]))]),
  .goal,
  .goal]

theorem validAB : runBatch exactAB (zoom 2 1 1 2) certAB = true := by
  decide +kernel

def certBB : List Cert := [
  (.step [38,56] 196 [(69,(.step [42,196] 37 [(49,(.over [42,49] 69 70 196)),(52,(.over [42,52] 69 70 196))])),(133,(.step [38,133] 56 [(41,(.over [70,133] 41 42 56)),(49,(.over [42,49] 70 133 196))]))]),
  (.step [56,70] 37 [(13,(.step [42,76] 37 [(49,(.jump [13,42,49,70])),(52,(.jump [13,42,52,70]))]))]),
  (.step [42,84] 37 [(49,(.step [56,70] 37 [(21,(.over [42,70] 21 37 49))]))]),
  (.step [38,140] 56 [(41,(.step [41,140] 38 [(52,.goal)])),(49,(.step [14,37] 56 [(152,(.over [49,152] 14 38 42)),(168,(.step [37,168] 14 [(28,(.jump [28,38,168,49]))]))]))]),
  .goal,
  (.step [42,148] 37 [(49,(.step [22,56] 37 [(133,(.over [22,42] 37 49 133)),(164,(.over [22,42] 37 49 164))]))]),
  .goal,
  (.step [6,192] 24 [(9,(.step [9,192] 6 [(20,.goal)])),(17,(.step [6,17] 192 [(72,(.step [17,72] 6 [(132,(.over [17,132] 10 66 72))])),(136,(.step [5,136] 66 [(80,(.step [10,17] 192 [(68,(.over [17,136] 6 66 68)),(132,(.step [80,132] 10 [(9,(.over [6,192] 9 17 24))]))]))]))]))]),
  .goal,
  .goal,
  .goal,
  .goal,
  .goal,
  .goal]

theorem validBB : runBatch exactBB (zoom 1 2 1 2) certBB = true := by
  decide +kernel

def isoBoard : Board := ⟨[⟨29,[30]⟩],[]⟩
def isoGoals : List (List ℕ) := [[]]
def isoTree : Cert := .goal
theorem isoValid : check isoBoard isoGoals isoTree = true := by
  decide +kernel

def pairABoard : Board := ⟨[⟨29,[30]⟩,⟨51,[58]⟩],[]⟩
def pairAGoals : List (List ℕ) := [[53],[57,23]]
def pairATree : Cert := (.step [30] 51 [(53,.goal),(57,(.step [57] 30 [(23,.goal)]))])
theorem pairAValid : check pairABoard pairAGoals pairATree = true := by
  decide +kernel

def pairBBoard : Board := ⟨[⟨29,[30]⟩,⟨120,[58]⟩],[]⟩
def pairBGoals : List (List ℕ) := [[89],[92,57]]
def pairBTree : Cert := (.step [58] 29 [(89,.goal),(92,(.step [92] 58 [(57,.goal)]))])
theorem pairBValid : check pairBBoard pairBGoals pairBTree = true := by
  decide +kernel

def mixedBoard : Board := ⟨[⟨29,[30]⟩,⟨51,[58]⟩,⟨116,[86]⟩],[]⟩
def mixedGoals : List (List ℕ) := [[92,60,23,85,53,54,27,57]]
def mixedTree : Cert := (.step [51,86] 29 [(60,(.step [51,60] 86 [(85,(.step [58,116] 29 [(23,(.step [58,86] 29 [(53,(.step [53,58] 86 [(92,(.step [53,86] 58 [(27,(.step [27,85] 60 [(54,(.step [54,85] 27 [(57,.goal)])),(114,(.over [27,53] 86 92 114))]))]))])),(113,(.over [29,58] 86 113 116))]))]))]))])
theorem mixedValid : check mixedBoard mixedGoals mixedTree = true := by
  decide +kernel

def threeABoard : Board := ⟨[⟨29,[30]⟩,⟨51,[58]⟩,⟨75,[90]⟩],[]⟩
def threeAGoals : List (List ℕ) := [[57,89,23,83,15,43]]
def threeATree : Cert := (.step [29,58] 75 [(83,(.step [29,83] 58 [(43,(.step [30,75] 51 [(53,(.jump [30,43,83,53])),(57,(.step [57,75] 30 [(23,(.step [23,43] 90 [(77,(.jump [23,43,90,77])),(89,(.step [51,89] 30 [(15,.goal)]))]))]))]))])),(99,(.step [30,51] 75 [(77,(.over [77,99] 30 58 90)),(89,(.step [51,89] 30 [(15,(.jump [15,58,89,99]))]))]))])
theorem threeAValid : check threeABoard threeAGoals threeATree = true := by
  decide +kernel

end PrivateCover.Full.Unique
