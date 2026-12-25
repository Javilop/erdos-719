module

public import PositionFour

/-! The threshold nine is optimal for the no-reciprocity condition on four rows. This example separates that condition from the covering inequality. -/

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

def eight : Family ℕ :=
  {{4,1,2,3},{5,0,2,3},{6,0,1,3},{7,0,1,2}}

theorem eight_shape :
    #eight = 4 ∧ #(ground eight) = 8 ∧ (∀ t ∈ eight, #t = 4) ∧
    (∀ t ∈ eight, ∀ u ∈ eight, t ≠ u → #(t ∩ u) ≤ 2) ∧
    ∀ t ∈ eight, ∀ u ∈ eight, ∀ v ∈ eight, u ≠ v → #(t \ (u ∪ v)) ≤ 1 := by
  decide +kernel

theorem at_most_one (s : mark t ⊆ t) (k : #(mark t) = 2)
    (b : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → #(t \ (u ∪ v)) ≤ 1) :
    #(A.filter fun u => Disjoint (mark t) u) ≤ 1 := by
  apply card_le_one.mpr
  intro u i v j
  obtain ⟨a,y⟩ := mem_filter.mp i
  obtain ⟨c,z⟩ := mem_filter.mp j
  by_contra ng
  have l : mark t ⊆ t \ (u ∪ v) := by
    refine subset_sdiff.mpr ⟨s,disjoint_left.mpr ?_⟩
    intro x h m
    exact (mem_union.mp m).elim (disjoint_left.mp y h) (disjoint_left.mp z h)
  have := (card_le_card l).trans (b _ a _ c ng)
  omega

theorem forced_many (d : NoRecip A mark) :
    #A * (#A - 1) ≤ 2 * ∑ t ∈ A, #(A.filter fun u => Disjoint (mark t) u) := by
  let f := fun t u => if Disjoint (mark t) u then 1 else 0
  have l : ∀ t ∈ A, #A - 1 ≤ (∑ u ∈ A, f t u) + (∑ u ∈ A, f u t) := by
    intro t a
    have e : #(A.filter fun u => t ≠ u) = #A - 1 := by
      have q : A.filter (fun u => t ≠ u) = A.erase t := by
        ext u
        rw [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩
      rw [q,card_erase_of_mem a]
    rw [←e,count_indicator,←sum_add_distrib]
    apply sum_le_sum
    intro u b
    split
    · rename_i n
      rcases d _ a _ b n with r | r
      · simp [f,r]
      simp [f,r]
    exact Nat.zero_le _
  have g := sum_le_sum l
  rw [sum_const,sum_add_distrib,sum_comm (f := fun t u => f u t)] at g
  simp only [Nat.two_mul,count_indicator]
  exact g

theorem eight_bad : ¬Good eight := by
  rintro ⟨mark,m,d⟩
  obtain ⟨b,_,_,_,q⟩ := eight_shape
  have l := sum_le_sum (s := eight) (g := fun _ => 1)
    (fun t h => at_most_one (m.subset _ h) (m.size _ h) (q _ h))
  have g := forced_many d
  rw [b] at g
  rw [sum_const] at l
  change _ ≤ #eight * 1 at l
  omega

theorem sharp_four : ∃ A : Family ℕ, Uniform A ∧ #A = 4 ∧ #(ground A) = 8 ∧ ¬ Good A := by
  obtain ⟨a,b,c,d,_⟩ := eight_shape
  exact ⟨_,⟨c,d⟩,a,b,eight_bad⟩

end Representatives.Positions
