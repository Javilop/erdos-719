module

public import PositionSharpProper

/-! There are minimally deficient examples with every even number of rows from six onwards. Every proper subfamily still meets the threshold. -/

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

theorem Step.chain (h : Step R U x D y a b) : Chain (mid R U D y b) (insert a D) x := by
  refine ⟨⟨h.uniform,h.twice,h.proper,h.deficit,h.bad⟩,insert_face h.pair h.left,
    disjoint_left.mp h.left_set.symm h.root_new,h.introduced,?_,fun _ i j => h.still_simple i j⟩
  exact ground_mono (subset_insert _ _) h.root_new

theorem chains (n : ℕ) :
    ∃ (R : Family ℕ) (U : Row ℕ) (x : ℕ), Chain R U x ∧ #(join R U x) = 6 + 2 * n := by
  induction n with
  | zero => exact ⟨_,_,_,start_chain,start_size.1⟩
  | succ n ih =>
    obtain ⟨R,U,x,c,d⟩ := ih
    obtain ⟨D,y,a,b,h⟩ := c.step
    exact ⟨_,_,_,h.chain,show #(extend R U x D y a b) = _ by rw [h.size,d];omega⟩

theorem sharp_even (n : ℕ) :
    ∃ A : Family ℕ, #A = 6 + 2 * n ∧ Uniform A ∧ DoubleUse A ∧
      5 * #A = 2 * #(ground A) + 2 ∧ Almost A ∧ ¬Good A := by
  obtain ⟨_,_,_,c,d⟩ := chains n
  exact ⟨_,d,c.critical.rows,c.critical.twice,c.critical.deficit,c.critical.proper,c.critical.bad⟩

theorem minimally_bad (n : ℕ) :
    ∃ A : Family ℕ, #A = 6 + 2 * n ∧ Critical A ∧ ∀ B ⊆ A, B ≠ A → Good B := by
  obtain ⟨_,_,_,c,d⟩ := chains n
  refine ⟨_,d,c.critical,?_⟩
  intro B i j
  apply expansion_marks (c.critical.rows.shrink i)
  intro C k
  exact c.critical.proper _ (k.trans i) fun e => j (Subset.antisymm i (e ▸ k))

end Sharp

end Representatives.Positions
