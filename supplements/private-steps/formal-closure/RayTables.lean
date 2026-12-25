module

public import Diagram
import all PrivateDirections

/-! One checked family of diagrams per pair of edge types. Only the deductions used later are requested. -/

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

def centre (u : ℕ) : Card := ⟨u,[u ^^^ 1 ^^^ 2]⟩

def priv (u h c : ℕ) := u ^^^ 1 ^^^ 2 ^^^ h ^^^ c

def cardA (u h f c : ℕ) : Card := ⟨priv u h c ^^^ f ^^^ 1,[priv u h c]⟩

def cardB (u h c z : ℕ) : Card := ⟨priv u h c ^^^ 2 ^^^ z,[priv u h c]⟩

def aaBoard (u h f c : ℕ) : Board :=
  ⟨[centre u,cardA u 4 8 16,cardA u h f c],[]⟩

def abBoard (u h c z : ℕ) : Board :=
  ⟨[centre u,cardA u 4 8 16,cardB u h c z],[]⟩

def bbBoard (u h c z : ℕ) : Board :=
  ⟨[centre u,cardB u 4 8 16,cardB u h c z],[]⟩

def aa (y z : List ℕ) (r : Tree) :=
  let u := mainMask 2 y
  let h := y.getD 0 0
  let f := y.getD 1 0
  let c := z.getD 0 0
  (cardA u 4 8 16).id == (cardA u h f c).id ||
    (8 != f && 8 != h && 4 != f) || verify (aaBoard u h f c) [] r

def mixedI (u z : ℕ) := [u ^^^ 1 ^^^ z,u ^^^ 4 ^^^ 2]

def mixedII (u h c z : ℕ) :=
  [[u ^^^ 8 ^^^ 2,u ^^^ 4 ^^^ 16,u ^^^ 1 ^^^ c,u ^^^ h ^^^ z],
   [u ^^^ 8 ^^^ 2,u ^^^ 4 ^^^ 16,u ^^^ 1 ^^^ z,u ^^^ h ^^^ c]]

def mixedIII (u : ℕ) := [[u ^^^ 4 ^^^ 16],[u ^^^ 8 ^^^ 16]]

def mixed (u h c z : ℕ) :=
  if h == 8 then (if z == 16 then [mixedI u z] else mixedII u h c z)
  else if h != 4 && z == 16 then mixedIII u else []

def ab (y z : List ℕ) (r : Tree) :=
  let u := mainMask 2 y
  let h := y.getD 0 0
  let c := z.getD 0 0
  let a := z.getD 1 0
  (cardA u 4 8 16).id == (cardB u h c a).id ||
    verify (abBoard u h c a) (mixed u h c a) r

def branchRows (u h c z : ℕ) :=
  [u ^^^ 1 ^^^ z,u ^^^ h ^^^ c] ++
    if c == 8 then [(cardB u 4 8 16).id ^^^ h ^^^ 4] else []

def branches (u h c z : ℕ) :=
  if 16 != z && 16 != c && 8 != z then [branchRows u h c z] else []

def bb (y z : List ℕ) (r : Tree) :=
  let u := mainMask 1 y
  let h := y.getD 0 0
  let c := z.getD 0 0
  let a := z.getD 1 0
  (cardB u 4 8 16).id == (cardB u h c a).id ||
    (16 != a && 4 == h) || verify (bbBoard u h c a) (branches u h c a) r

end PrivateCover.Full.Finite
