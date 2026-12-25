module

public import PositionCut

/-! Theorem 3, sufficient condition. No reduction to labelled incidence tables is needed. -/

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

theorem Uniform.groups (o : Uniform A) : Groups A A ∅ :=
  ⟨o.size,Subset.refl _,by simp,o.apart,by simp,by simp⟩

theorem small_good (o : Uniform A) (d : #A ≤ 3) : Good A := by
  obtain ⟨_,r⟩ := three_orient o.apart d
  exact oriented_marks o.groups r

theorem four_marks (o : Uniform A) (b : #A = 4) (m : 9 ≤ #(ground A)) :
    ∃ mark, Marks A mark ∧ NoRecip A mark := by
  by_cases d : Reduced A
  swap
  · unfold Reduced at d
    push Not at d
    obtain ⟨t,h,l⟩ := d
    have r := small_good (o.shrink (erase_subset t A))
      (show #(A.erase t) ≤ 3 by have := card_erase_add_one h;omega)
    exact r.add l h
  by_contra ng
  obtain ⟨t,u,v,w,_,l,r,s⟩ := private_cut o d b (private_excess o d b m) ng
  have x := card_le_card s
  have y := card_union_le (uniquePts A ∪ (t ∩ u)) (v ∩ w)
  have z := card_union_le (uniquePts A) (t ∩ u)
  have := d.bound
  omega

theorem four_alternative (p : Input F A J) (b : #A = 4) (m : 9 ≤ #(ground A)) :
    FullOutcome F (#A + #J) :=
  Good.outcome (four_marks (input_uniform p) b m) p

theorem four_bound (p : Input F A J) (b : #A = 4) (m : 9 ≤ #(ground A))
    (h : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  (four_alternative p b m).bound h

theorem four_decomposition (h : C ⊆ W.powersetCard 3)
    (p : Input (tetrahedra W C) A J) (b : #A = 4) (m : 9 ≤ #(ground A))
    (n : #A + #J = packingNumber (tetrahedra W C)) : Decomposes W C :=
  from_cover h (four_bound p b m n)

end Representatives.Positions
