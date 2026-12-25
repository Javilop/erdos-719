module

public import PositionRestore

/-! Moving the connector back would contradict the obstruction at the preceding stage. -/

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

theorem good_insert (o : Marks A mark) (n : NoRecip A mark) (w : R ⊆ A)
    (s : E ⊆ t) (c : #E = 2)
    (g : ∀ u ∈ R, Disjoint E u ∨ Disjoint (mark u) t) : Good (insert t R) := by
  let f := Function.update mark t E
  have a : ∀ u, u ≠ t → f u = mark u := fun _ e => Function.update_of_ne e _ _
  have b : f t = E := Function.update_self _ _ _
  apply Good.of_parts (mark := f)
  · intro u i
    by_cases h : u = t
    · rwa [h,b]
    rw [a _ h]
    exact o.subset _ (w ((mem_insert.mp i).resolve_left h))
  · intro u i
    by_cases h : u = t
    · rwa [h,b]
    rw [a _ h]
    exact o.size _ (w ((mem_insert.mp i).resolve_left h))
  intro u i v j d
  by_cases h : u = t
  · subst u
    rw [a _ d.symm,b]
    exact g _ ((mem_insert.mp j).resolve_left d.symm)
  have l := (mem_insert.mp i).resolve_left h
  by_cases e : v = t
  · subst v
    rw [a _ h,b]
    exact (g _ l).symm
  rw [a _ h,a _ e]
  exact n _ (w l) _ (w ((mem_insert.mp j).resolve_left e)) d

theorem Step.bad (h : Step R U x D y a b) : ¬Good (extend R U x D y a b) := by
  rintro ⟨mark,o,n⟩
  have v := h.middle_sub (mem_insert_self _ _)
  obtain ⟨T,r,c,s,f⟩ := restore_pair (o.subset _ v) (o.size _ v) h.old.outside
  exact h.old.critical.bad (good_insert o n h.outside_sub r c
    (fun _ i => h.restore o n i r s f))

end Sharp

end Representatives.Positions
