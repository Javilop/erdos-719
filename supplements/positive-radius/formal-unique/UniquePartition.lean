module

public import UniqueSharp
import all PrivateDirections

/-! A packed tetrahedron contributes one complete piece, and each uncovered triple contributes another. Every input triple belongs to exactly one piece. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Submission
open Finset Full Full.Unique
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M N A B C H : Finset (Finset α)} {s t u v w p q V : Finset α}


def partitionsTriples (V : Finset α) (H P : Finset (Finset α)) : Prop :=
  (∀ t ∈ P, t ⊆ V ∧ (#t = 3 ∨ #t = 4) ∧ ∀ a ⊆ t, #a = 3 → a ∈ H) ∧
  ∀ a ∈ H, ∃! t, t ∈ P ∧ a ⊆ t

def pieces (H M : Finset (Finset α)) := M ∪ (H \ shadow M)

theorem no_common_three (p : packing 4 M) (i : u ∈ M) (j : v ∈ M)
    (a : #s = 3) (b : s ⊆ u) (c : s ⊆ v) : u = v := by
  by_contra ng
  have x := p _ i _ j ng
  have y := card_le_card (subset_inter b c)
  omega

theorem packed_shadow (s : M ⊆ tetrahedra V H) (p : packing 4 M) :
    shadow M ⊆ H ∧ #(shadow M) = 4 * #M := by
  constructor
  · intro a i
    obtain ⟨b,t,j,k⟩ := mem_shadow.mp i
    exact (mem_tetrahedra.mp (s j)).2.2 _ k b
  have d : (M : Set (Finset α)).PairwiseDisjoint (powersetCard 3) := by
    intro u i v j n
    apply disjoint_left.mpr
    intro a b c
    obtain ⟨e,g⟩ := mem_powersetCard.mp b
    exact n (no_common_three p i j g e (mem_powersetCard.mp c).1)
  have f : ∀ t ∈ M, #(t.powersetCard 3) = 4 := by
    intro t j
    rw [card_powersetCard,(mem_tetrahedra.mp (s j)).2.1]
    decide
  rw [shadow,card_biUnion d,sum_congr rfl f]
  simp [Nat.mul_comm]

theorem partition_count (h : H ⊆ V.powersetCard 3)
    (s : M ⊆ tetrahedra V H) (p : packing 4 M) :
    #(pieces H M) + 3 * #M = #H := by
  have d : Disjoint M (H \ shadow M) := by
    apply disjoint_left.mpr
    intro t i j
    have x := (mem_tetrahedra.mp (s i)).2.1
    have y := (mem_powersetCard.mp (h (mem_sdiff.mp j).1)).2
    omega
  obtain ⟨a,b⟩ := packed_shadow s p
  have g := card_sdiff_add_card_eq_card a
  rw [pieces,card_union_of_disjoint d]
  omega

theorem packed_partition (h : H ⊆ V.powersetCard 3)
    (s : M ⊆ tetrahedra V H) (p : packing 4 M) :
    partitionsTriples V H (pieces H M) := by
  constructor
  · intro t j
    rcases mem_union.mp j with i | i
    · obtain ⟨a,b,c⟩ := mem_tetrahedra.mp (s i)
      exact ⟨a,.inr b,c⟩
    have l := (mem_sdiff.mp i).1
    obtain ⟨x,y⟩ := mem_powersetCard.mp (h l)
    exact ⟨x,.inl y,fun a b c =>
      (eq_of_subset_of_card_le b (y.trans c.symm).le).symm ▸ l⟩
  intro a i
  have y := (mem_powersetCard.mp (h i)).2
  have f : ∀ t ∈ H \ shadow M, a ⊆ t → t = a := by
    intro t j l
    exact (eq_of_subset_of_card_le l
      (((mem_powersetCard.mp (h (mem_sdiff.mp j).1)).2).trans y.symm).le).symm
  by_cases n : a ∈ shadow M
  · obtain ⟨_,u,j,k⟩ := mem_shadow.mp n
    refine ⟨u,⟨mem_union_left _ j,k⟩,?_⟩
    rintro t ⟨l,r⟩
    rcases mem_union.mp l with z | z
    · exact no_common_three p z j y r k
    exact False.elim ((mem_sdiff.mp z).2 ((f t z r).symm ▸ n))
  refine ⟨a,⟨mem_union_right _ (mem_sdiff.mpr ⟨i,n⟩),Subset.refl _⟩,?_⟩
  rintro t ⟨l,r⟩
  rcases mem_union.mp l with z | z
  · exact False.elim (n (mem_shadow.mpr ⟨y,t,z,r⟩))
  exact f t z r

end PrivateCover.Submission
