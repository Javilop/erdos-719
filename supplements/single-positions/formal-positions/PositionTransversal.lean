module

public import PositionDistinct

/-! Deleting one row from every minimal obstruction is optimal. The bound also controls any family of disjoint deficient sets. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
variable {γ : Type*} [DecidableEq γ] {N : α → Finset γ}
  {X Y Z R B D : Finset α} {x y z : α} {v : γ}

def criticalSets (N : α → Finset γ) (X : Finset α) :=
  X.powerset.filter (Critical N)

def Separated (C : Finset (Finset α)) :=
  ∀ Y ∈ C, ∀ Z ∈ C, Y ≠ Z → Disjoint Y Z

omit [DecidableEq α] in
theorem mem_critical : Y ∈ criticalSets N X ↔ Y ⊆ X ∧ Critical N Y := by
  simp only [criticalSets,mem_filter,mem_powerset]

theorem Limited.separated (p : Limited N X) : Separated (criticalSets N X) := by
  intro Y m Z l n
  obtain ⟨i,h⟩ := mem_critical.mp m
  obtain ⟨j,g⟩ := mem_critical.mp l
  exact h.apart p g i j n

theorem deletion (N : α → Finset γ) (X : Finset α) :
    ∃ R ⊆ X, #R ≤ #(criticalSets N X) ∧ Enough N (X \ R) := by
  let C := criticalSets N X
  have a : ∀ i : {Y // Y ∈ C}, ∃ x, x ∈ i.val := fun i =>
    (mem_critical.mp i.property).2.some
  choose f h using a
  refine ⟨C.attach.image f,?_,?_,?_⟩
  · intro x m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact (mem_critical.mp i.property).1 (h i)
  · exact card_image_le.trans (show #C.attach = #C from card_attach).le
  intro Y m
  by_contra! ng
  obtain ⟨Z,t,s⟩ := Small.critical (show Small N Y from ng)
  let i : {Y // Y ∈ C} := ⟨Z,mem_critical.mpr ⟨(t.trans m).trans sdiff_subset,s⟩⟩
  exact (mem_sdiff.mp (m (t (h i)))).2 (mem_image_of_mem _ (mem_attach _ i))

theorem Small.met (h : Small N Y) (i : Y ⊆ X) (p : Enough N (X \ R)) :
    ∃ x ∈ Y, x ∈ R := by
  by_contra! ng
  exact Nat.not_lt_of_ge (p Y fun _ a => mem_sdiff.mpr ⟨i a,ng _ a⟩) h

theorem Separated.cost {C : Finset (Finset α)} (s : Separated C)
    (a : ∀ Y ∈ C, Y ⊆ X ∧ Small N Y) (p : Enough N (X \ R)) : #C ≤ #R := by
  have d : ∀ i : {Y // Y ∈ C}, ∃ x ∈ i.val, x ∈ R :=
    fun i => (a _ i.property).2.met (a _ i.property).1 p
  choose f k l using d
  rw [← (show #C.attach = #C from card_attach)]
  refine card_le_card_of_injOn f (fun i _ => l i) ?_
  intro i _ j _ e
  apply Subtype.ext
  by_contra ng
  exact disjoint_left.mp (s _ i.property _ j.property ng) (k i) (e.symm ▸ k j)

theorem Limited.optimum (p : Limited N X) :
    ∃ R ⊆ X, #R = #(criticalSets N X) ∧ Enough N (X \ R) := by
  obtain ⟨R,m,a,b⟩ := deletion N X
  refine ⟨R,m,le_antisymm a (p.separated.cost ?_ b),b⟩
  exact fun Y i => ⟨(mem_critical.mp i).1,(mem_critical.mp i).2.1⟩

end Representatives.Positions
