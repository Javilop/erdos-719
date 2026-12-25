module

public import CycleRows
import all PrivateDirections

/-! The only contacts are at one position, or between a connector and one of the alternatives at the next position. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Cycle
open Finset Submission Full
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}

variable {i j k : Ix n} {a b : Bool} {v w : Vertex n} {t u r : Cell n} {M N : System n}
  {x y : Pick}


theorem option_centers (g : Touch 4 (row i (some b)) (row j x)) (a : Bool) :
    (i,a) ∈ row j x := by
  by_contra ng
  have f : ∀ z ∈ row i (some b), z ≠ (i,a) → z ∈ row j x :=
    fun z l q => by_contra fun m =>
      q (touch_only (row_size _ _) g l m (at_center i _ a) ng)
  obtain ⟨k,l,_⟩ := cycle_distinct i
  have d := exclusive (i := i) (b := b) (j := j) (x := x)
    (f _ (by simp [mem_option]) (by simp [k]))
    (f _ (by simp [mem_option]) (by simp [l]))
  exact ng (by rw [d.1];exact at_center _ _ _)

theorem same_pos (i : Ix n) (x y : Pick) : Touch 4 (row i x) (row i y) := by
  have g : ∀ a b, Touch 4 (row i (some a)) (row i (some b)) := by
    intro a b
    apply touch_except (row_size _ _) (next i,a)
    rintro ⟨j,l⟩ h m
    rw [mem_option] at h ⊢
    grind only
  have k : ∀ a, Touch 4 (row i (some a)) (row i none) := by
    intro a
    apply touch_except (row_size _ _) (prev i,false)
    rintro ⟨j,l⟩ h m
    rw [mem_option] at h
    rw [mem_link]
    grind only
  cases x <;> cases y
  · exact touch_self (row_size _ _)
  · exact rev (k _)
  · exact k _
  exact g _ _

theorem next_pos (i : Ix n) (b : Bool) :
    Touch 4 (row i (some b)) (row (prev i) none) := by
  apply touch_except (row_size _ _) (next i,b)
  rintro ⟨j,l⟩ h m
  rw [mem_option] at h
  rw [mem_link,next_prev]
  grind only

theorem links_equal (g : Touch 4 (row i none) (row j none)) : i = j := by
  have sub : row i none ⊆ row j none := by
    rintro ⟨k,b⟩ e
    by_contra ng
    have q : (k,!b) ∈ row i none := mem_link.mpr (mem_link.mp e)
    have r : (k,!b) ∉ row j none := fun h => ng (mem_link.mpr (mem_link.mp h))
    have f := (Prod.mk.inj (touch_only (row_size _ _) g e ng q r)).2
    cases b <;> contradiction
  exact (row_inj (eq_of_subset_of_card_le sub (by rw [row_size,row_size]))).1

theorem alt_contacts :
    Touch 4 (row i (some b)) (row j x) ↔ i = j ∨ i = next j ∧ x = none := by
  constructor
  · intro h
    rcases doubled (option_centers h false) (option_centers h true) with e | ⟨e,k⟩
    · exact .inl e.symm
    exact .inr ⟨by rw [e,next_prev],k⟩
  rintro (rfl | ⟨e,rfl⟩)
  · exact same_pos _ _ _
  rw [e]
  simpa only [prev_next] using next_pos (next j) b

theorem contacts :
    Touch 4 (row i x) (row j y) ↔
      i = j ∨ x = none ∧ y ≠ none ∧ j = next i ∨ y = none ∧ x ≠ none ∧ i = next j := by
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [ne_eq,not_true_eq_false,or_false,and_false,false_and]
      exact ⟨links_equal,fun e => e ▸ same_pos i none none⟩
    | some b =>
      constructor
      · intro h
        have g := alt_contacts.mp (rev h)
        grind only
      intro h
      apply rev
      apply alt_contacts.mpr
      grind only
  | some b =>
    rw [alt_contacts]
    grind only

end PrivateCover.Cycle
