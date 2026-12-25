module

public import Seal
import all PrivateDirections

/-! Tests for a second designation and for ordinary neighbours at a designated single. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Finite
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g : α} {i j l m n o : ℕ}

variable {X : Chart α}

variable {L Q P R S U V W : List α} {Y Z : List ℕ}

def innCount (book : Bool) := if book then 2 else 3
def outCount (book : Bool) := if book then 3 else 2

def firstSeal (b : Bool) (Y : List ℕ) : Seal :=
  ⟨mainMask (innCount b) Y,b,sequence 2 (innCount b),sequence (2 + innCount b) (outCount b)⟩

def nextSeal (b c : Bool) (Y Z : List ℕ) : Seal :=
  ⟨mainMask (innCount b) Y,c,Y,Z⟩

def doubled (d e : Seal) : Board :=
  ⟨centre d.root :: (d.cards ++ e.cards),d.extras ++ e.extras⟩

def neighbour (d : Seal) (c : Card) : Board :=
  ⟨[centre d.root,c] ++ d.cards,d.extras⟩

def coincide (b c : Bool) (Y Z : List ℕ) (g : Tree) :=
  let d := firstSeal b Y
  let e := nextSeal b c Y Z
  d.dir == e.dir || verify (doubled d e) [] g

def leftA (b : Bool) (Y Z : List ℕ) (g : Tree) :=
  let d := firstSeal b Y
  let c := cardA d.root (Y.getD 0 0) (Y.getD 1 0) (Z.getD 0 0)
  c.id == d.other || (!b && decide (Y.getD 1 0 ∉ d.inner)) ||
    verify (neighbour d c) [] g

def leftB (b : Bool) (Y Z : List ℕ) (g : Tree) :=
  let d := firstSeal b Y
  let c := cardB d.root (Y.getD 0 0) (Z.getD 0 0) (Z.getD 1 0)
  c.id == d.other || Y.getD 0 0 == d.dir || verify (neighbour d c) [] g

def sealTest (b c : Bool) (ts : List Tree) :=
  batch (coincide b c) (zoom (innCount b) (outCount b) (innCount c) (outCount c)) ts

def testA (b : Bool) (ts : List Tree) :=
  batch (leftA b) (zoom (innCount b) (outCount b) 2 1) ts

def testB (b : Bool) (ts : List Tree) :=
  batch (leftB b) (zoom (innCount b) (outCount b) 1 2) ts

end PrivateCover.Full.Finite
