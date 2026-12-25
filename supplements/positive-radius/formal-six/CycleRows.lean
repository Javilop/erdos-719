module

public import CycleIndex
public import Mathlib.Data.Fintype.Option
import all PrivateDirections

/-! Two alternative rows per position and one connector to the next position. A pair of points in columns two apart uniquely determines the alternative row containing it. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Cycle
open Finset Submission Full
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}

variable {i j k : Ix n} {a b : Bool} {v w : Vertex n} {t u r : Cell n} {M N : System n}
  {x y : Pick}


def row (i : Ix n) : Pick → Cell n
  | none => {(i,false),(i,true),(next i,false),(next i,true)}
  | some b => {(i,false),(i,true),(prev i,false),(next i,b)}

def family (n : ℕ) : System n := univ.image fun z : Ix n × Pick => row z.1 z.2
def chosen (f : Ix n → Pick) : System n := univ.image fun i => row i (f i)

theorem mem_family : t ∈ family n ↔ ∃ i x, row i x = t := by
  simp [family]

theorem mem_chosen {f : Ix n → Pick} : t ∈ chosen f ↔ ∃ i, row i (f i) = t := by
  simp [chosen]

theorem member (i : Ix n) (x : Pick) : row i x ∈ family n := mem_family.mpr ⟨i,x,rfl⟩

theorem chosen_sub (f : Ix n → Pick) : chosen f ⊆ family n := by
  intro t h
  obtain ⟨i,rfl⟩ := mem_chosen.mp h
  exact member i (f i)

theorem mem_link : (j,a) ∈ row i none ↔ j = i ∨ j = next i := by
  cases a <;> simp [row]

theorem mem_option :
    (j,a) ∈ row i (some b) ↔ j = i ∨ j = prev i ∧ a = false ∨ j = next i ∧ a = b := by
  cases a <;> simp [row]

theorem at_center (i : Ix n) (x : Pick) (a : Bool) : (i,a) ∈ row i x := by
  cases x <;> simp [mem_link,mem_option]

theorem in_range (h : (j,a) ∈ row i x) : close i j := by
  cases x <;> simp only [mem_link,mem_option] at h <;> unfold close <;> grind only

theorem row_size (i : Ix n) (x : Pick) : #(row i x) = 4 := by
  obtain ⟨h,k,m,_⟩ := cycle_distinct i
  cases x <;> simp [row,h.symm,k.symm,m]

theorem family_size (h : t ∈ family n) : #t = 4 := by
  obtain ⟨i,x,rfl⟩ := mem_family.mp h
  exact row_size _ _

theorem exclusive (h : (prev i,false) ∈ row j x) (g : (next i,b) ∈ row j x) :
    j = i ∧ x = some b := by
  obtain rfl : j = i := common (in_range h) (in_range g)
  obtain ⟨p,q,m,_⟩ := cycle_distinct j
  cases x with
  | none => simp [mem_link,p,m] at h
  | some c =>
    simp [mem_option,q,m.symm] at g
    exact ⟨rfl,congrArg some g.symm⟩

theorem doubled (h : (i,false) ∈ row j x) (g : (i,true) ∈ row j x) :
    j = i ∨ j = prev i ∧ x = none := by
  cases x with
  | none =>
    rcases mem_link.mp h with e | e
    · exact .inl e.symm
    rw [e]
    exact .inr ⟨(prev_next j).symm,rfl⟩
  | some c =>
    have d := cycle_distinct j
    rw [mem_option] at h g
    grind only

theorem row_inj (h : row i x = row j y) : i = j ∧ x = y := by
  cases x with
  | some b =>
    have q := exclusive (i := i) (j := j) (x := y) (b := b)
      (by rw [←h,mem_option];simp) (by rw [←h,mem_option];simp)
    exact ⟨q.1.symm,q.2.symm⟩
  | none =>
    cases y with
    | some b =>
      have q := exclusive (i := j) (j := i) (x := none) (b := b)
        (by rw [h,mem_option];simp) (by rw [h,mem_option];simp)
      exact False.elim (by cases q.2)
    | none =>
      have a : i = j ∨ i = next j := mem_link.mp
        (show (i,false) ∈ row j none by rw [←h];exact at_center _ _ _)
      have b : j = i ∨ j = next i := mem_link.mp
        (show (j,false) ∈ row i none by rw [h];exact at_center _ _ _)
      refine ⟨?_,rfl⟩
      rcases a with e | e
      · exact e
      rcases b with d | d
      · exact d.symm
      rw [d] at e
      have f := (cycle_distinct (next i)).2.2.1
      rw [prev_next] at f
      exact False.elim (f e)

theorem family_count (n : ℕ) : #(family n) = (n+7) * 3 := by
  unfold family
  rw [card_image_of_injOn (by
    intro z _ w _ h
    exact Prod.ext (row_inj h).1 (row_inj h).2)]
  rw [card_univ,Fintype.card_prod,Fintype.card_fin]
  congr 1

theorem chosen_count (f : Ix n → Pick) : #(chosen f) = n+7 := by
  unfold chosen
  rw [card_image_of_injOn (fun _ _ _ _ h => (row_inj h).1),card_univ,Fintype.card_fin]

end PrivateCover.Cycle
