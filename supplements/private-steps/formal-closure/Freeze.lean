module

public import WidePayment
import all PrivateDirections

/-! Freeze the exceptional positions. The private lists and every induced remaining family used by the local test agree with the originals. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}


def GoodOutside (k : ℕ) (F M D : Finset (Row α)) :=
  ∀ u ∈ M \ D, ∃ p, Private k F M u p

theorem private_after (size : ∀ u ∈ F, #u = k) (s : D ⊆ M) (e : u ∈ M \ D) :
    Private k (remaining k F D) (M \ D) u p ↔ Private k F M u p := by
  rw [private_remaining size (mem_sdiff.mp e).2,sdiff_union_of_subset s]

theorem single_after (size : ∀ u ∈ F, #u = k) (s : D ⊆ M) (e : u ∈ M \ D) :
    Sits k (remaining k F D) (M \ D) u ↔ Sits k F M u := by
  simp only [Sits,Single,private_after size s e]

theorem link_after (size : ∀ u ∈ F, #u = k) (s : D ⊆ M)
    (e : u ∈ M \ D) (g : v ∈ M \ D) :
    Link k (remaining k F D) (M \ D) u v ↔ Link k F M u v := by
  simp only [Link,private_after size s e,private_after size s g]

theorem family_after (k : ℕ) (F : Finset (Row α)) (s : D ⊆ M) (g : I ⊆ M \ D) :
    remaining k (remaining k F D) ((M \ D) \ I) = remaining k F (M \ I) := by
  ext u
  simp only [mem_remaining]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a,fun z hz => ?_⟩
    by_cases h : z ∈ D
    · exact b _ h
    obtain ⟨x,n⟩ := mem_sdiff.mp hz
    exact c _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨x,h⟩,n⟩)
  rintro ⟨a,b⟩
  exact ⟨⟨a,fun z j => b z (mem_sdiff.mpr ⟨s j,fun h => (mem_sdiff.mp (g h)).2 j⟩)⟩,
    fun z j => b z (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp j).1).1,(mem_sdiff.mp j).2⟩)⟩

theorem after_freeze (rank : 3 ≤ k) (size : ∀ u ∈ F, #u = k)
    (sub : M ⊆ F) (pk : Packing k M) (mx : Maximum k F M) (s : D ⊆ M)
    (pos : GoodOutside k F M D) (check : Local k F M D) :
    Frame k (remaining k F D) (M \ D) := by
  refine ⟨rank,fun u h => size u (mem_remaining.mp h).1,?_,?_,?_,?_,?_⟩
  · intro u e
    obtain ⟨hu,n⟩ := mem_sdiff.mp e
    exact mem_remaining.mpr ⟨sub hu,fun v j => pk _ hu _ (s j) (fun f => n (f.symm ▸ j))⟩
  · exact fun _ a _ b => pk _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1
  · have j := maximum_remaining size sub pk mx (sdiff_subset (s := M) (t := D))
    have i : M \ (M \ D) = D := by
      ext z
      simp only [mem_sdiff]
      have h := fun l => @s z l
      grind only
    rwa [i] at j
  · intro u e
    obtain ⟨p,h⟩ := pos _ e
    exact ⟨p,(private_after size s e).mpr h⟩
  intro u a v b w c x y z i j l
  rw [family_after k F s (sub_triple a b c)]
  rw [single_after size s a,single_after size s b,single_after size s c] at l
  exact check u a v b w c x y z ((link_after size s a b).mp i) ((link_after size s a c).mp j) l

theorem thaw (rank : 3 ≤ k) (size : ∀ u ∈ F, #u = k)
    (sub : M ⊆ F) (s : D ⊆ M) (c : Covered k (remaining k F D) (M \ D)) :
    ∃ A, Faces k A ∧ #A ≤ (k - 1) * #M + #D ∧ ∀ t ∈ F, Hits A t := by
  obtain ⟨B,h,b,g⟩ := c
  refine ⟨D.biUnion allFaces ∪ B,faces_union
    (faces_bundle fun u e => (full_cost (size _ (sub (s e)))).1) h,?_,?_⟩
  · have j := unionBound D allFaces k fun _ e => (full_cost (size _ (sub (s e)))).2
    have d := card_sdiff_add_card_eq_card s
    have x : #D * (k - 1) + #D = #D * k := by
      rw [←Nat.mul_succ,show (k - 1).succ = k by omega]
    apply (card_union_le _ _).trans
    rw [Nat.mul_comm,←d,Nat.add_mul]
    omega
  intro t ht
  by_cases a : ∃ u ∈ D, Touch k u t
  · obtain ⟨u,i,o⟩ := a
    exact hit_mono (allHit rank (size _ (sub (s i))) o) ((bundle_sub i).trans subset_union_left)
  exact hit_mono (g _ (mem_remaining.mpr ⟨ht,fun u e =>
    flip (not_touch.mp (fun o => a ⟨_,e,o⟩))⟩)) subset_union_right

theorem testing (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : Packing k M)
    (test : Tested k F M) : Active k F M :=
  fun _ a _ b _ c _ _ _ _ _ _ => tested_remaining size sub pk test (sub_triple a b c)

end PrivateCover.Full
