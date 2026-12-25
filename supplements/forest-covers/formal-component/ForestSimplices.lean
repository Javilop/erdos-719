module

public import ForestCorollary

/-! Complete sets and their disjoint shadows in general rank. This is the counting argument behind the rank-three application, now with arbitrary face size. -/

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

namespace Forests

def complete (n : ℕ) (W : Row α) (F : Family α) :=
  (W.powersetCard (n + 1)).filter fun t => t.powersetCard n ⊆ F

def extremal (n : ℕ) (W : Row α) :=
  ((W.powersetCard n).powerset.filter fun A => complete n W A = ∅).sup card

def rankPacking (n : ℕ) (F : Family α) := (F.powerset.filter (SeparatedRows n)).sup card

def rankParts (n : ℕ) (F A : Family α) := A ∪ (F \ A.biUnion (powersetCard n))

def RankPartition (n : ℕ) (W : Row α) (F C : Family α) :=
  (∀ t ∈ C, t ⊆ W ∧ (#t = n ∨ #t = n + 1) ∧ t.powersetCard n ⊆ F) ∧
  ∀ q ∈ F, ∃! t, t ∈ C ∧ q ⊆ t

def Concludes (n : ℕ) (W : Row α) (F : Family α) :=
  ∃ C, RankPartition n W F C ∧ #C + n * rankPacking n (complete n W F) = #F ∧
    #C ≤ extremal n W

theorem mem_complete : t ∈ complete n W F ↔ t ⊆ W ∧ #t = n + 1 ∧ t.powersetCard n ⊆ F := by
  simp only [complete,mem_filter,mem_powersetCard,and_assoc]

theorem rank_attained (n : ℕ) (F : Family α) :
    ∃ A ⊆ F, SeparatedRows n A ∧ #A = rankPacking n F := by
  have p : (F.powerset.filter (SeparatedRows n)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [SeparatedRows]⟩⟩
  obtain ⟨A,m,e⟩ := exists_mem_eq_sup _ p card
  obtain ⟨b,h⟩ := mem_filter.mp m
  exact ⟨A,mem_powerset.mp b,h,e.symm⟩

theorem unique_complete (p : SeparatedRows n A) (m : t ∈ A) (l : u ∈ A)
    (s : #q = n) (a : q ⊆ t) (b : q ⊆ u) : t = u :=
  by_contra fun ng => Nat.not_lt_of_ge (s.ge.trans (card_le_card (subset_inter a b))) (p _ m _ l ng)

theorem rank_cost (h : F ⊆ W.powersetCard n) (m : A ⊆ complete n W F)
    (p : SeparatedRows n A) : #(rankParts n F A) + n * #A = #F := by
  have d : (A : Set (Row α)).PairwiseDisjoint (powersetCard n) := by
    intro t a u b q
    refine disjoint_left.mpr ?_
    intro z x y
    obtain ⟨c,e⟩ := mem_powersetCard.mp x
    exact q (unique_complete p a b e c (mem_powersetCard.mp y).1)
  have g : A.biUnion (powersetCard n) ⊆ F := by
    intro t l
    obtain ⟨_,i,j⟩ := mem_biUnion.mp l
    exact (mem_complete.mp (m i)).2.2 j
  have b := card_sdiff_add_card_eq_card g
  have q : ∀ t ∈ A, #(t.powersetCard n) = n + 1 := by
    intro t i
    rw [card_powersetCard,(mem_complete.mp (m i)).2.1,Nat.choose_succ_self_right]
  rw [card_biUnion d,sum_const_nat q,Nat.mul_comm #A,Nat.add_mul,Nat.one_mul] at b
  have r : Disjoint A (F \ A.biUnion (powersetCard n)) := by
    refine disjoint_left.mpr ?_
    intro t i j
    have := (mem_powersetCard.mp (h (mem_sdiff.mp j).1)).2
    have := (mem_complete.mp (m i)).2.1
    omega
  rw [rankParts,card_union_of_disjoint r]
  omega

end Forests

end Representatives.Positions
