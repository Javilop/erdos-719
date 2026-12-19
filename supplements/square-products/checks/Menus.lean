/-
  Part of the local selection argument for Square exchanges in products of packings.
  Lean 4.34.1, default prelude.  Coordinates are as in the accompanying README.
-/
namespace SquareProducts

structure Choice where
  held : Nat
  uses : Nat → Prop
  atSlot : Nat → Nat

-- On a common base the tip sets are disjoint.  On different bases the
-- crossed slot in the other choice carries a tip from this choice.
structure Menu (a b : Choice) : Prop where
  disjoint : a.held = b.held → ∀ t, a.uses t → b.uses t → False
  crossed : a.held ≠ b.held → a.uses (b.atSlot a.held)
  legal : ∀ j, b.held ≠ j → b.atSlot j ≠ j

-- Contact by equal tips, or reciprocal contact with distinct partners.
def Forbidden (i j : Nat) (a c : Choice) : Prop :=
  (a.held ≠ j ∧ c.held ≠ i ∧ a.atSlot j = c.atSlot i) ∨
  (a.held = j ∧ c.held = i ∧ a.uses j ∧ c.uses i)

-- The two old partners already contain i and j, so they cannot have another
-- point t in common when their two inside points are j and i, respectively.
def Packing (i j : Nat) (a c : Choice) : Prop :=
  a.held = j → c.held = i → a.uses j → c.uses i →
  ∀ t, t ≠ i → t ≠ j → a.uses t → c.uses t → False

theorem perfect_linked {i j : Nat} {a b c d : Choice}
    (l : Menu a b) (r : Menu c d) (old : Packing i j a c)
    (first : Forbidden i j a c) (second : Forbidden i j b d) :
    a.held ≠ j := by
  intro ah
  rcases first with ⟨avoid, _⟩ | ⟨_, ch, aj, ci⟩
  · exact avoid ah
  rcases second with ⟨bh, dh, same⟩ | ⟨bh, _, bj, _⟩
  · have bt := l.crossed (fun h => bh (h.symm.trans ah))
    have dt := r.crossed (fun h => dh (h.symm.trans ch))
    rw [ah, same] at bt
    rw [ch] at dt
    refine old ah ch aj ci (d.atSlot i) (r.legal i dh) ?_ bt dt
    rw [← same]
    exact l.legal j bh
  · exact l.disjoint (ah.trans bh.symm) j aj bj

-- A short menu at one of three owners has just one surviving choice.
-- Its held point is another owner's hole, since it deletes the free slot.
def ShortConflict (i j hi hj : Nat) : Prop :=
  hi = hj ∨ (hi = j ∧ hj = i)

private theorem absent {i j hi hj : Nat} (diff : hi ≠ hj)
    (miss : hi ≠ j ∨ hj ≠ i) (h : ShortConflict i j hi hj) : False := by
  rcases h with e | ⟨l,r⟩
  · exact diff e
  exact miss.elim (fun q => q l) (fun q => q r)

theorem short_triangle {i j k hi hj hk : Nat}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ih : hi = j ∨ hi = k) (jh : hj = i ∨ hj = k) (kh : hk = i ∨ hk = j)
    (a : ShortConflict i j hi hj)
    (b : ShortConflict j k hj hk)
    (c : ShortConflict k i hk hi) : False := by
  have ji := Ne.symm ij
  have ki := Ne.symm ik
  have kj := Ne.symm jk
  rcases ih with p | p <;> rcases jh with q | q <;> rcases kh with r | r <;>
    subst hi hj hk <;>
    first
    | solve | apply absent _ _ a <;> first | assumption | left; assumption | right; assumption
    | solve | apply absent _ _ b <;> first | assumption | left; assumption | right; assumption
    | solve | apply absent _ _ c <;> first | assumption | left; assumption | right; assumption

-- Residual edge colours alternate around every closed walk without
-- immediate reversals.  They are the two deletion slots on its common pair.
def alternate : Nat → Bool → Bool
  | 0, bit => bit
  | n+1, bit => !(alternate n bit)

theorem even_walk (n : Nat) (bit : Bool) : alternate (2*n) bit = bit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, alternate, alternate, ih]
    cases bit <;> rfl

theorem no_odd_cycle (n : Nat) (bit : Bool) :
    alternate (2*n+1) bit ≠ bit := by
  rw [alternate, even_walk]
  cases bit <;> decide

#print axioms perfect_linked
#print axioms short_triangle
#print axioms no_odd_cycle

end SquareProducts
