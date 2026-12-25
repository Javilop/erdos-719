module

public import UniqueOrders
import all PrivateDirections

/-! Each point precedes a fixed disjoint pair in exactly a third of the common orders. All expectation identities are equalities of natural numbers. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

variable {U C E L : Row α} {Ω : Finset (α → ℕ)} {φ : α → ℕ} {σ : Equiv.Perm α}


theorem first_pair : First φ a {b,c} ↔ φ a < φ b ∧ φ a < φ c := by simp [First]

theorem Orders.exchange_one (o : Orders U Ω) (i : a ∈ U) (j : b ∈ U)
    (n : c ≠ a) (m : c ≠ b) :
    ∑ φ ∈ Ω, occurs (First φ a {b,c}) = ∑ φ ∈ Ω, occurs (First φ b {a,c}) := by
  rw [o.relabel (stable_swap i j) (fun φ => occurs (First φ a {b,c}))]
  simp only [first_pair,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne n m]

theorem Orders.third (o : Orders U Ω) (i : a ∈ U) (j : R ⊆ U) (n : a ∉ R)
    (m : #R = 2) :
    3 * ∑ φ ∈ Ω, occurs (First φ a R) = #Ω := by
  obtain ⟨b,c,v,rfl⟩ := card_eq_two.mp m
  have b' := j (mem_insert_self _ _)
  have c' := j (show c ∈ ({b,c} : Row α) by simp)
  have d : a ≠ b := fun e => n (e.symm ▸ mem_insert_self _ _)
  have e : a ≠ c := fun x => n (by rw [x];simp)
  have l := o.exchange_one i b' e.symm v.symm
  have r := o.exchange_one i c' d.symm v
  rw [pair_comm c b] at r
  have s :
      ∑ φ ∈ Ω, (occurs (First φ a {b,c}) + occurs (First φ b {a,c}) +
        occurs (First φ c {a,b})) = ∑ _φ ∈ Ω, 1 := by
    refine sum_congr rfl ?_
    intro φ h
    have q : φ a ≠ φ b := fun w => d (o.strict φ h i b' w)
    have z : φ a ≠ φ c := fun w => e (o.strict φ h i c' w)
    have p : φ b ≠ φ c := fun w => v (o.strict φ h b' c' w)
    simp only [first_pair,occurs]
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,←l,←r] at s
  simp at s
  omega

theorem Orders.later (o : Orders U Ω) (i : a ∈ U) (j : R ⊆ U) (n : a ∉ R)
    (m : #R = 2) :
    3 * ∑ φ ∈ Ω, occurs (¬ First φ a R) = 2 * #Ω := by
  have e := o.third i j n m
  have l :
      ∑ φ ∈ Ω, (occurs (First φ a R) + occurs (¬ First φ a R)) =
        ∑ _φ ∈ Ω, 1 := by
    refine sum_congr rfl ?_
    intro φ _
    by_cases h : First φ a R <;> simp [occurs,h]
  rw [sum_add_distrib] at l
  simp at l
  omega

omit [DecidableEq α] in
theorem count_occurs (U : Row α) (P : α → Prop) [DecidablePred P] :
    #(U.filter P) = ∑ x ∈ U, occurs (P x) := by
  have e : ∑ x ∈ U, (if P x then 1 else 0 : ℕ) = #(U.filter P) := by
    simp
  rw [←e]
  exact sum_congr rfl (fun _ _ => by simp [occurs])

theorem Orders.before_count (o : Orders U Ω) (i : C ⊆ U) (j : R ⊆ U) (n : Disjoint C R)
    (m : #R = 2) :
    3 * ∑ φ ∈ Ω, #(C.filter fun a => First φ a R) = #C * #Ω := by
  simp only [count_occurs]
  rw [sum_comm,mul_sum]
  have z : ∑ _a ∈ C, #Ω = #C * #Ω := by simp
  rw [←z]
  exact sum_congr rfl fun _ h => o.third (i h) j (disjoint_left.mp n h) m

theorem Orders.after_count (o : Orders U Ω) (i : C ⊆ U) (j : R ⊆ U) (n : Disjoint C R)
    (m : #R = 2) :
    3 * ∑ φ ∈ Ω, #(C.filter fun a => ¬ First φ a R) = #C * (2 * #Ω) := by
  simp only [count_occurs]
  rw [sum_comm,mul_sum]
  have z : ∑ _a ∈ C, 2 * #Ω = #C * (2 * #Ω) := by simp
  rw [←z]
  exact sum_congr rfl fun _ h => o.later (i h) j (disjoint_left.mp n h) m

end PrivateCover.Full.Unique
