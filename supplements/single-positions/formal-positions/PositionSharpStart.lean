module

public import PositionSharpBase

/-! Each of the two outer doubled pairs consumes at least one of its connector points. The middle pair cannot choose either side to avoid the other. -/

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

theorem forced_touch (o : Marks A mark) (d : NoRecip A mark)
    (m : t ∈ A) (s : v ∈ A) (r : w ∈ A)
    (tv : t ≠ v) (tw : t ≠ w) (vw : v ≠ w)
    (l : t \ u = {x,y}) (p : x ∈ t) (q : y ∈ t)
    (e : v = {x,a,b,c}) (f : w = {y,a,b,z}) : ¬Disjoint (mark t) u := by
  intro h
  have g : mark t = {x,y} := eq_of_subset_of_card_le
    (by rw [←l];exact subset_sdiff.mpr ⟨o.subset _ m,h⟩)
    (by rw [o.size _ m];exact card_le_two)
  rcases pair_uses_end o d s r vw e f with i | i
  · exact choice_excludes d m s tv p (by rw [e];simp) (by rw [g];simp) i
  exact choice_excludes d m r tw q (by rw [f];simp) (by rw [g];simp) i

theorem start_bad : ¬Good start := by
  rintro ⟨f,o,h⟩
  have a : ({0,1,2,3} : Row ℕ) ∈ start := by decide +kernel
  have b : ({0,1,4,5} : Row ℕ) ∈ start := by decide +kernel
  rcases h _ a _ b (by decide +kernel) with q | q
  · apply forced_touch (x := 2) (y := 3) (a := 6) (b := 7) (c := 8) (z := 9)
      o h a (v := {2,6,7,8}) (w := {3,6,7,9}) _ _ _ _ _ _ _ _ rfl rfl q <;> decide +kernel
  apply forced_touch (x := 4) (y := 5) (a := 10) (b := 11) (c := 12) (z := 13)
    o h b (v := {4,10,11,12}) (w := {5,10,11,13}) _ _ _ _ _ _ _ _ rfl rfl q <;> decide +kernel

theorem start_critical : Critical start :=
  ⟨start_uniform,start_twice,start_proper,by rw [start_size.1,start_size.2],start_bad⟩

theorem start_chain : Chain body {6,7,8} 2 := by
  refine ⟨start_critical,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Sharp

end Representatives.Positions
