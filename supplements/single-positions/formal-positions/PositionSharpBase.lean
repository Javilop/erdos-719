module

public import PositionEight

/-! A smaller obstruction for Theorem 2. Two cycles are connected by a double edge. Subdividing a simple edge adds two rows and five points. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

namespace Sharp

def DoubleUse (A : Family α) := ∀ x ∈ ground A, #(uses A x) ≤ 2

def Almost (A : Family α) := ∀ B ⊆ A, B ≠ A → 5 * #B ≤ 2 * #(ground B)

structure Critical (A : Family α) : Prop where
  rows : Uniform A
  twice : DoubleUse A
  proper : Almost A
  deficit : 5 * #A = 2 * #(ground A) + 2
  bad : ¬Good A

def join (R : Family α) (U : Row α) (x : α) := insert (insert x U) R

structure Chain (R : Family α) (U : Row α) (x : α) : Prop where
  critical : Critical (join R U x)
  triple : #U = 3
  outside : x ∉ U
  newRow : insert x U ∉ R
  used : x ∈ ground R
  simple : ∀ t ∈ R, x ∈ t → Disjoint t U

theorem pair_uses_end (o : Marks A mark) (d : NoRecip A mark)
    (m : t ∈ A) (l : u ∈ A) (n : t ≠ u) {d' : α} (b' : t = {x,a,b,c}) (e : u = {y,a,b,d'}) :
    x ∈ mark t ∨ y ∈ mark u := by
  by_contra ng
  rcases d _ m _ l n with v | v
  · have s : mark t ⊆ {c} := by
      intro z i
      have j := o.subset _ m i
      have h := disjoint_left.mp v i
      rw [b'] at j
      rw [e] at h
      simp only [mem_insert,mem_singleton] at j h ⊢
      grind only
    have := card_le_card s
    rw [o.size _ m,card_singleton] at this
    omega
  have s : mark u ⊆ {d'} := by
    intro z i
    have j := o.subset _ l i
    have h := disjoint_left.mp v i
    rw [e] at j
    rw [b'] at h
    simp only [mem_insert,mem_singleton] at j h ⊢
    grind only
  have := card_le_card s
  rw [o.size _ l,card_singleton] at this
  omega

omit [DecidableEq α] in
theorem choice_excludes (d : NoRecip A mark)
    (m : t ∈ A) (l : u ∈ A) (n : t ≠ u)
    (a : x ∈ t) (b : x ∈ u) (c : x ∈ mark t) : x ∉ mark u := by
  intro y
  rcases d _ m _ l n with r | r
  · exact disjoint_left.mp r c b
  exact disjoint_left.mp r y a

def body : Family ℕ :=
  {{0,1,2,3},{0,1,4,5},{3,6,7,9},{4,10,11,12},{5,10,11,13}}

def start : Family ℕ := join body {6,7,8} 2

theorem start_size : #start = 6 ∧ #(ground start) = 14 := by decide +kernel

theorem start_uniform : Uniform start := by
  constructor
  · decide +kernel
  unfold Packing Avoid
  decide +kernel

theorem start_twice : DoubleUse start := by
  unfold DoubleUse
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem start_proper : Almost start := by
  intro B h n
  have d : ∀ B ∈ start.powerset, B ≠ start → 5 * #B ≤ 2 * #(ground B) := by
    decide +kernel
  exact d _ (mem_powerset.mpr h) n

end Sharp

end Representatives.Positions
