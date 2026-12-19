/-
  Some local implications for independent squares.
  Lean 4.34.1, default prelude.
-/
namespace IndependentSquares

-- The two tips have opposite core/rim roles under a reversal.
-- The omitted index specifies the only free face out of three.
theorem exclusive_priority (a b : Fin 3) (side : Fin 3 → Bool)
    (first : ∀ i, i ≠ a → side i = true)
    (second : ∀ i, i ≠ b → side i = false) : False := by
  have meet : ∃ i : Fin 3, i ≠ a ∧ i ≠ b := by
    by_cases h : (0 : Fin 3) ≠ a ∧ (0 : Fin 3) ≠ b
    · exact ⟨0, h⟩
    by_cases h' : (1 : Fin 3) ≠ a ∧ (1 : Fin 3) ≠ b
    · exact ⟨1, h'⟩
    exact ⟨2, by omega⟩
  obtain ⟨i, u, v⟩ := meet
  have clash := (first i u).symm.trans (second i v)
  contradiction

-- Fix the central colour. The other two positions specify the opposite
-- colour at the left and right neighbours. L means local, D assigned double.
theorem no_obstruction {lL cL rL lD cD rD : Prop}
    (locals : lL → cL → rL → False)
    (doubles : lD → rD → False)
    (atMostOne : lL → cD → rL → False)
    (noMixedLeft : lD → cL → rL → False)
    (noMixedRight : lL → cL → rD → False)
    (notExposedLeft : lL → cD → rD → False)
    (notExposedRight : lD → cD → rL → False)
    (left : lL ∨ lD) (centre : cL ∨ cD) (right : rL ∨ rD) : False := by
  rcases left with l | l <;> rcases centre with c | c <;> rcases right with r | r
  · exact locals l c r
  · exact noMixedRight l c r
  · exact atMostOne l c r
  · exact notExposedLeft l c r
  · exact noMixedLeft l c r
  · exact doubles l r
  · exact notExposedRight l c r
  · exact doubles l r

inductive Slot where
  | empty | red | blue | both

def Slot.r : Slot → Bool
  | .red | .both => true
  | _ => false

def Slot.b : Slot → Bool
  | .blue | .both => true
  | _ => false

def permitted (a b c : Slot) : Bool :=
  !(a.r && b.b && c.r || a.b && b.r && c.b)

def clear (a b c d : Slot) : Bool :=
  permitted a b c && permitted b c d && permitted c d a && permitted d a b

def cost (a b c d : Slot) : Nat :=
  let red := a.r.toNat + b.r.toNat + c.r.toNat + d.r.toNat
  let blue := a.b.toNat + b.b.toNat + c.b.toNat + d.b.toNat
  let joint := a.r && a.b || b.r && b.b || c.r && c.b || d.r && d.b
  if joint && red % 2 == 1 && blue % 2 == 1 then
    1 + red / 2 + blue / 2
  else
    (red + 1) / 2 + (blue + 1) / 2

set_option maxHeartbeats 1000000 in
theorem two_faces (a b c d : Slot) : clear a b c d → cost a b c d ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms exclusive_priority
#print axioms no_obstruction
#print axioms two_faces

end IndependentSquares
