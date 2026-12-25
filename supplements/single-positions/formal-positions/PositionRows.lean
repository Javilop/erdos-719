module

public import PositionAssignment

/-! The compatible assignment criterion expressed entirely with the singles and paired rows of the input. -/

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

variable {assign : Row α → Part α}

variable {pick : Row α → Row α}

theorem assignment_of_rows (p : Input F A J) (m : Marks A mark)
    (a : RowAssignment F A J mark pick) :
    Assignment F (marked A mark) (foldAll J) ∅ (position mark ∘ pick) := by
  constructor
  · intro t h _
    obtain ⟨i,j⟩ := a.chosen _ ((waiting_iff p).mpr h)
    exact ⟨mem_image_of_mem _ i,by rw [Function.comp_apply,m.owner_eq i];exact j⟩
  intro t u i _ j _ e
  have v := (waiting_iff p).mpr i
  have w := (waiting_iff p).mpr j
  exact (joinable_iff p).mp (a.agrees t u v w (m.inject (a.chosen _ v).1 (a.chosen _ w).1 e))

theorem rows_of_assignment (p : Input F A J) (m : Marks A mark)
    (a : Assignment F (marked A mark) (foldAll J) ∅ assign) :
    RowAssignment F A J mark (owner ∘ assign) := by
  have r : ∀ t, Waiting F A J mark t → ∃ u ∈ A, position mark u = assign t := by
    intro t h
    exact mem_image.mp (a.owner _ ((waiting_iff p).mp h) (notMem_empty _)).1
  constructor
  · intro t h
    obtain ⟨u,i,e⟩ := r t h
    refine ⟨?_,(a.owner _ ((waiting_iff p).mp h) (notMem_empty _)).2⟩
    rw [Function.comp_apply,←e,m.owner_eq i]
    exact i
  intro t u i j d
  apply (joinable_iff p).mpr
  apply a.agree _ _ ((waiting_iff p).mp i) (notMem_empty _) ((waiting_iff p).mp j) (notMem_empty _)
  obtain ⟨v,f,k⟩ := r t i
  obtain ⟨w,g,l⟩ := r u j
  simp only [Function.comp_apply,←k,←l,m.owner_eq f,m.owner_eq g] at d
  rw [←k,←l,d]

theorem compatibility_alternative (p : Input F A J) (m : Marks A mark)
    (a : RowAssignment F A J mark pick) :
    (∃ B ⊆ F, Packing B ∧ #B = #A + #J + 1) ∨ ∃ C, Covers F C ∧ #C ≤ 3 * (#A + #J) := by
  have h := assigned_alternative (p.attach.attach m) (assignment_of_rows p m a)
  rwa [m.count,p.count] at h

theorem compatibility_bound (p : Input F A J) (m : Marks A mark)
    (a : RowAssignment F A J mark pick) (n : #A + #J = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F :=
  FullOutcome.bound (compatibility_alternative p m a) n

theorem compatibility_decomposition (h : C ⊆ W.powersetCard 3)
    (p : Input (tetrahedra W C) A J) (m : Marks A mark)
    (a : RowAssignment (tetrahedra W C) A J mark pick) (n : #A + #J = packingNumber (tetrahedra W C)) :
    Decomposes W C :=
  from_cover h (compatibility_bound p m a n)

end Representatives.Positions
