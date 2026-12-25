module

public import UniquePoints
import all PrivateDirections

/-! Common-order accounting for grids. An attached hand contributes at most four thirds of a face in expectation, a pivot at most two thirds. -/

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

variable {B' : Finset (Piece α)} {s₁ s₂ s₃ : Roster α} {e₁ e₂ e₃ : Entry α}

variable [Nonempty α] {Y : Scene 4 F M} {C E L U : Row α}
  {Ω : Finset (α → ℕ)} {φ : α → ℕ} {K : Pattern α} {N : Piece α}

variable {Z : Market Y}


theorem supplement_cost (o : Orders U Ω) (i : C ⊆ U) (j : R ⊆ U)
    (n : Disjoint C R) (m : #R = 2) (k : Deal Y I s₁ K) (h : UClass K) :
    3 * (∑ φ ∈ Ω, #(supplement R C φ K)) ≤ 2 * credit #I K * #Ω := by
  have g := k.shape
  cases K with
  | hand r H =>
    have w : #(C ∩ H) ≤ 3 := (card_le_card inter_subset_right).trans g.1.le
    have d := o.after_count (Subset.trans (inter_subset_left (s₂ := H)) i) j
      (disjoint_of_subset_left inter_subset_left n) m
    have v := Nat.mul_le_mul_right (2 * #Ω) w
    have p : 3 * ∑ φ ∈ Ω, #(trim (late R (C ∩ H) φ)) ≤
        2 * ∑ φ ∈ Ω, #(late R (C ∩ H) φ) := by
      rw [mul_sum,mul_sum]
      exact sum_le_sum fun _ _ => trim_bound ((card_filter_le _ _).trans w)
    simp only [supplement,credit,late] at p ⊢
    omega
  | pivot r a =>
    have w : #(C ∩ {a}) ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
    have d := o.after_count (Subset.trans (inter_subset_left (s₂ := {a})) i) j
      (disjoint_of_subset_left inter_subset_left n) m
    have v := Nat.mul_le_mul_right (2 * #Ω) w
    simp only [supplement,credit,late]
    omega
  | _ => exact False.elim h

def Market.buy (Z : Market Y) (I : Piece α) (R C : Row α) (φ : α → ℕ) :=
  (C.filter fun a => First φ a R) ∪
    (Z.attached I).biUnion (fun J => supplement R C φ (Z.kind J))

theorem Market.buy_sub (Z : Market Y) (I : Piece α) (R C : Row α) (φ : α → ℕ) :
    Z.buy I R C φ ⊆ C := by
  apply union_subset (filter_subset _ _)
  intro x i
  obtain ⟨J,_,l⟩ := mem_biUnion.mp i
  exact supplement_sub _ _ _ _ l

theorem Market.buy_hit (h : ¬UClass (Z.kind I)) (x : Z.Need I φ e₁)
    (v : e₁.1 = R) (d : e₁.2 ⊆ C) : ∃ a ∈ e₁.2, a ∈ Z.buy I R C φ := by
  subst R
  by_cases q : Earlier φ e₁.2 e₁.1
  · obtain ⟨a,i,j⟩ := q
    exact ⟨a,i,mem_union_left _ (mem_filter.mpr ⟨d i,j⟩)⟩
  obtain ⟨J,i,j⟩ := (Market.receives h x).resolve_right q
  obtain ⟨l,_,u,_⟩ := mem_attached.mp i
  obtain ⟨a,f,k⟩ := supplement_hit (Z.terms _ l) u j.2.2.1 j.2.2.2.twin.left d q
  exact ⟨a,f,mem_union_right _ (mem_biUnion.mpr ⟨J,i,k⟩)⟩

theorem Market.buy_cost (o : Orders Z.ground Ω) (i : C ⊆ Z.ground) (j : R ⊆ Z.ground)
    (n : Disjoint C R) (m : #R = 2) (I : Piece α) :
    3 * (∑ φ ∈ Ω, #(Z.buy I R C φ)) ≤ (#C + 2 * Z.incoming I) * #Ω := by
  have v : ∑ φ ∈ Ω, #(Z.buy I R C φ) ≤
      ∑ φ ∈ Ω, (#(C.filter fun a => First φ a R) +
        ∑ J ∈ Z.attached I, #(supplement R C φ (Z.kind J))) := by
    refine sum_le_sum ?_
    intro φ _
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  rw [sum_add_distrib,sum_comm (s := Ω) (t := Z.attached I)] at v
  apply le_trans (Nat.mul_le_mul_left 3 v)
  rw [Nat.mul_add,o.before_count i j n m,Nat.add_mul]
  apply Nat.add_le_add_left
  rw [mul_sum,Market.incoming,mul_sum,sum_mul]
  refine sum_le_sum ?_
  intro J a
  obtain ⟨b,_,h,_⟩ := mem_attached.mp a
  exact supplement_cost o i j n m (Z.terms _ b) h

end PrivateCover.Full.Unique
