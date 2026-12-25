module

public import RadiusSearch
import all PrivateDirections

/-! A cycle of length n+7. Two points sit over each position. The first three lemmas below record only the elementary geometry of this cycle. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Cycle
open Finset Submission Full
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}


abbrev Ix (n : ℕ) := Fin (n+7)
abbrev Vertex (n : ℕ) := Ix n × Bool
abbrev Cell (n : ℕ) := Finset (Vertex n)
abbrev System (n : ℕ) := Finset (Cell n)
abbrev Pick := Option Bool

variable {i j k : Ix n} {a b : Bool} {v w : Vertex n} {t u : Cell n} {M N : System n}

def next (i : Ix n) : Ix n :=
  if h : i.val + 1 < n + 7 then ⟨i.val + 1,h⟩ else 0

def prev (i : Ix n) : Ix n :=
  if h : 0 < i.val then ⟨i.val-1,by omega⟩ else ⟨n+6,by omega⟩

theorem next_val (i : Ix n) : (next i).val = (if i.val + 1 < n+7 then i.val+1 else 0) := by
  unfold next
  split <;> rfl

theorem prev_val (i : Ix n) : (prev i).val = (if 0 < i.val then i.val-1 else n+6) := by
  unfold prev
  split <;> rfl

theorem next_prev (i : Ix n) : next (prev i) = i := by
  rw [Fin.ext_iff,next_val,prev_val]
  split_ifs <;> omega

theorem prev_next (i : Ix n) : prev (next i) = i := by
  rw [Fin.ext_iff,prev_val,next_val]
  split_ifs <;> omega

theorem cycle_distinct (i : Ix n) :
    prev i ≠ i ∧ next i ≠ i ∧ prev i ≠ next i ∧
    prev (prev i) ≠ next i ∧ prev i ≠ next (next i) ∧ prev (prev i) ≠ next (next i) := by
  simp only [ne_eq,Fin.ext_iff,prev_val,next_val]
  split_ifs <;> omega

theorem cycle_invariant (P : Ix n → Prop) (h : ∀ i, P i → P (next i))
    (i : Ix n) (a : P i) : ∀ j, P j := by
  have wrap : ∀ d : ℕ, ∀ k : Ix n, n+7 = k.val + d → P k → P 0 := by
    intro d
    induction d with
    | zero => intro k m;omega
    | succ d ih =>
      intro k m g
      have q := h _ g
      by_cases l : k.val+1 < n+7
      · exact ih (next k) (by rw [next_val,ite_eq_left l];omega) q
      rwa [show next k = 0 by simp [next,l]] at q
  have grow : ∀ d : ℕ, ∀ k : Ix n, k.val = d → P k := by
    intro d
    induction d with
    | zero =>
      intro k m
      have e : k = 0 := Fin.ext m
      rw [e]
      exact wrap (n+7-i.val) i (by omega) a
    | succ d ih =>
      intro k m
      rw [←next_prev k]
      exact h _ (ih _ (by rw [prev_val];split <;> omega))
  exact fun j => grow _ _ rfl

def close (i j : Ix n) : Prop := j = i ∨ j = prev i ∨ j = next i

theorem close.flip (h : close i j) : close j i := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr (next_prev i).symm)
  exact .inr (.inl (prev_next i).symm)

theorem common (a : close j (prev i)) (b : close j (next i)) : j = i := by
  have c := a.flip
  have d := b.flip
  unfold close at c d
  rw [next_prev] at c
  rw [prev_next] at d
  have e := cycle_distinct i
  grind only

end PrivateCover.Cycle
