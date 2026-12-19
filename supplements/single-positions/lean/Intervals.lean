/-
  Expansion and reciprocal contacts in products of four-sets
  Javi Lopez, with OpenAI Codex (GPT-6). Lean 4.34.1 and the Standard Library.

  Part I gives the assignment and cut tests on a run of arbitrary length.
  Edges are numbered from 0 to n - 1. L i and R i mean that the left
  or right endpoint of edge i, respectively, is blocked.
-/
import Std

namespace SinglePositions

def Bad (n : Nat) (L R : Nat → Prop) : Prop :=
  ∃ i j, i ≤ j ∧ j < n ∧ L i ∧ R j

def Cut (n : Nat) (L R : Nat → Prop) (q : Nat) : Prop :=
  q ≤ n ∧ (∀ i, i < n → L i → q ≤ i) ∧ (∀ j, j < n → R j → j < q)

/-- In an assignment, A i means choosing left at i. The last condition
    forbids consecutive choices of right and then left. -/
def Allowed (n : Nat) (L R A : Nat → Prop) : Prop :=
  (∀ i, i < n → L i → ¬ A i) ∧ (∀ j, j < n → R j → A j) ∧
  (∀ i, i + 1 < n → A (i+1) → A i)

theorem cut_iff (n : Nat) (L R : Nat → Prop) :
    (∃ q, Cut n L R q) ↔ ¬ Bad n L R := by
  constructor
  · rintro ⟨q, _, left, right⟩ ⟨i, j, hij, hj, hl, hr⟩
    have := left i (by omega) hl
    have := right j hj hr
    omega
  · induction n with
    | zero =>
      intro _
      exact ⟨0, Nat.le_refl _, fun i h => by omega, fun j h => by omega⟩
    | succ n ih =>
      intro h
      by_cases last : R n
      · refine ⟨n+1, Nat.le_refl _, ?_, ?_⟩
        · intro i hi hl
          exact (h ⟨i, n, by omega, by omega, hl, last⟩).elim
        · exact fun _ hj _ => hj
      · have tail : ¬ Bad n L R := by
          rintro ⟨i, j, hij, hj, hl, hr⟩
          exact h ⟨i, j, hij, by omega, hl, hr⟩
        obtain ⟨q, hq, left, right⟩ := ih tail
        refine ⟨q, by omega, ?_, ?_⟩
        · intro i hi hl
          by_cases hlast : i = n
          · omega
          · exact left i (by omega) hl
        · intro j hj hr
          have hlast : j ≠ n := by
            intro eq
            exact last (eq ▸ hr)
          exact right j (by omega) hr

theorem assignment_iff (n : Nat) (L R : Nat → Prop) :
    (∃ A, Allowed n L R A) ↔ ¬ Bad n L R := by
  constructor
  · rintro ⟨A, left, right, steps⟩ ⟨i, j, hij, hj, hl, hr⟩
    have descend : ∀ t, t < n → i ≤ t → A t → A i := by
      intro t
      induction t with
      | zero =>
        intro _ ht value
        have eq : i = 0 := by omega
        exact eq.symm ▸ value
      | succ t ih =>
        intro ht hit value
        by_cases eq : i = t + 1
        · exact eq.symm ▸ value
        · exact ih (by omega) (by omega) (steps t ht value)
    exact left i (by omega) hl (descend j hj hij (right j hj hr))
  · intro h
    obtain ⟨q, _, left, right⟩ := (cut_iff n L R).mpr h
    refine ⟨fun i => i < q, ?_, right, ?_⟩
    · exact fun i hi hl => Nat.not_lt_of_ge (left i hi hl)
    · intro i _ hnext
      exact Nat.lt_trans (Nat.lt_succ_self i) hnext

#print axioms cut_iff
#print axioms assignment_iff

/- Part II checks the representatives printed in Section 4.
   Each entry is (row, representatives), both as lists of point names.
   It verifies the displayed choices on these nine types. The proof that
   the types exhaust the nine-point case is in the article. -/

abbrev Entry := List Nat × List Nat
def away (x y : Entry) : Bool := x.2.all (fun a => !(y.1.contains a))
def correct (x : Entry) : Bool :=
  x.1.length == 4 && x.2.length == 2 &&
  decide x.1.Nodup && decide x.2.Nodup &&
  x.2.all (fun a => x.1.contains a)
def valid (rows : List Entry) : Bool :=
  rows.length == 4 && decide (rows.map Prod.fst).Nodup &&
  rows.all correct && rows.all (fun x =>
    rows.all (fun y => x == y || away x y || away y x))

def choices : List (List Entry) := [
  [([0,2,3,4],[0,2]), ([1,5,6,7],[1,7]), ([2,5,6,8],[5,6]), ([3,4,7,8],[3,4])],
  [([0,2,3,4],[0,2]), ([1,2,5,6],[1,5]), ([5,6,7,8],[7,8]), ([3,4,7,8],[3,4])],
  [([0,2,3,4],[0,2]), ([1,2,5,6],[1,5]), ([3,5,7,8],[3,7]), ([4,6,7,8],[4,6])],
  [([0,3,4,8],[0,3]), ([1,3,5,8],[1,5]), ([2,6,7,8],[2,8]), ([4,5,6,7],[4,6])],
  [([0,3,4,8],[0,3]), ([1,5,6,8],[1,5]), ([2,3,5,7],[2,7]), ([4,6,7,8],[4,6])],
  [([0,3,4,8],[0,3]), ([1,3,5,8],[1,5]), ([2,5,6,7],[2,6]), ([4,6,7,8],[4,8])],
  [([0,4,7,8],[0,4]), ([1,5,7,8],[1,5]), ([2,6,7,8],[2,7]), ([3,4,5,6],[3,6])],
  [([0,4,7,8],[0,4]), ([1,5,7,8],[1,8]), ([2,5,6,7],[2,5]), ([3,4,6,8],[3,6])],
  [([0,4,5,8],[0,4]), ([1,4,6,8],[1,6]), ([2,6,7,8],[2,7]), ([3,5,7,8],[3,5])]]

theorem nine : choices.length = 9 ∧ choices.all valid = true := by
  decide +kernel

#print axioms nine

end SinglePositions
