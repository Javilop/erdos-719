module

public import PositionBase

/-! Counting incidences gives a precise restriction after all deletions of rows with two private points. -/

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

theorem count_indicator {β : Type*} (W : Finset β) (p : β → Prop) [DecidablePred p] :
    #(W.filter p) = ∑ x ∈ W, if p x then 1 else 0 := by
  rw [card_eq_sum_ones,sum_filter]

theorem count_relation {ι β : Type*} (X : Finset ι) (Y : Finset β) (r : ι → β → Prop)
    [∀ i b, Decidable (r i b)] :
    (∑ i ∈ X, #(Y.filter (r i))) = ∑ b ∈ Y, #(X.filter fun i => r i b) := by
  simp only [count_indicator]
  rw [sum_comm]

theorem count_by_rows (A : Family α) (W : Row α) :
    (∑ x ∈ W, #(uses A x)) = ∑ t ∈ A, #(t ∩ W) := by
  unfold uses
  rw [count_relation W A (fun x t => x ∈ t)]
  apply sum_congr rfl
  intro t _
  apply congrArg card
  ext x
  simp only [mem_filter,mem_inter]
  exact and_comm

theorem Uniform.incidences (o : Uniform A) : (∑ x ∈ ground A, #(uses A x)) = #A * 4 := by
  rw [count_by_rows]
  exact sum_const_nat fun _ h => by rw [inter_eq_left.mpr (in_ground h),o.size _ h]

theorem solo_count (A : Family α) : (∑ t ∈ A, #(solo A t)) = #(uniquePts A) := by
  unfold solo
  rw [←count_by_rows,sum_const_nat (fun _ m => (mem_unique.mp m).2),Nat.mul_one]

theorem Reduced.bound (p : Reduced A) : #(uniquePts A) ≤ #A := by
  rw [←solo_count]
  exact (sum_le_sum (g := fun _ => 1) p).trans (by rw [sum_const];exact (Nat.mul_one _).le)

theorem Uniform.incidence_bound (o : Uniform A) :
    2 * #(ground A) + #(frequent A) ≤ #A * 4 + #(uniquePts A) := by
  have b : ∀ x ∈ ground A, 2 + (if 3 ≤ #(uses A x) then 1 else 0) ≤
      #(uses A x) + (if #(uses A x) = 1 then 1 else 0) := by
    intro x m
    have := used m
    split <;> split <;> omega
  have d := sum_le_sum b
  rw [sum_add_distrib,sum_add_distrib,o.incidences,sum_const] at d
  rw [uniquePts,frequent,count_indicator,count_indicator,Nat.mul_comm 2]
  exact d

theorem Reduced.tight (r : Reduced A) (o : Uniform A) (e : 5 * #A ≤ 2 * #(ground A)) :
    #(uniquePts A) = #A ∧ frequent A = ∅ := by
  have := o.incidence_bound
  have := r.bound
  rw [←card_eq_zero (s := frequent A)]
  omega

theorem Reduced.one (r : Reduced A) (e : #(uniquePts A) = #A) (h : t ∈ A) :
    #(solo A t) = 1 := by
  by_contra ng
  have l := sum_lt_sum (g := fun _ => 1) r ⟨t,h,lt_of_le_of_ne (r _ h) ng⟩
  rw [solo_count,e,sum_const] at l
  simp at l

theorem no_third (q : frequent A = ∅) (l : t ∈ A) (i : x ∈ t \ solo A t) :
    #(uses A x) = 2 := by
  have d := shared l i
  have e := in_ground l (mem_sdiff.mp i).1
  have r : x ∉ frequent A := by rw [q];simp
  have h : ¬3 ≤ #(uses A x) := fun j => r (mem_frequent.mpr ⟨e,j⟩)
  omega

end Representatives.Positions
