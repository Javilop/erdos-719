module

public import ForestLink

/-! Lift the pairs bought inside the link. At each packed row buy one further label per prefix point. Pairs never used in a link row may be discarded. -/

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

def lifted (H : Row α) (A B : Family α) :=
  ((B.filter (Disjoint H)).image fun p => H ∪ p) ∪
    A.biUnion fun t => H.image fun x => (H ∪ t).erase x

theorem lifted_cost (H : Row α) (k : #B ≤ 2 * #A) :
    #(lifted H A B) ≤ (#H + 2) * #A := by
  apply (card_union_le _ _).trans
  have v : #(A.biUnion fun t => H.image fun x => (H ∪ t).erase x) ≤ #A * #H := by
    refine card_biUnion_le.trans ?_
    have q := sum_le_sum (s := A) (g := fun _ => #H)
      (fun t _ => card_image_le (s := H) (f := fun x => (H ∪ t).erase x))
    rw [sum_const] at q
    exact q
  exact (Nat.add_le_add (card_image_le.trans ((card_filter_le _ _).trans k)) v).trans
    (by rw [Nat.add_mul,Nat.mul_comm #A,Nat.add_comm])

theorem lifted_size (o : Sets (#H + 3) F) (a : A ⊆ link F H) (d : Sets 2 B) :
    Sets (#H + 2) (lifted H A B) := by
  intro t m
  rcases mem_union.mp m with l | l
  · obtain ⟨p,h,rfl⟩ := mem_image.mp l
    obtain ⟨b,e⟩ := mem_filter.mp h
    rw [card_union_of_disjoint e,d _ b]
  obtain ⟨p,h,r⟩ := mem_biUnion.mp l
  obtain ⟨x,g,rfl⟩ := mem_image.mp r
  have e := card_erase_add_one (mem_union_left p g)
  have f := o _ (restore_link (a h)).1
  omega

theorem lifted_inside (h : H ⊆ u) (l : Hits B (u \ H)) :
    Hits (lifted H A B) u := by
  obtain ⟨p,m,b⟩ := l
  have f : Disjoint H p := disjoint_left.mpr fun _ x k => (mem_sdiff.mp (b k)).2 x
  exact ⟨_,mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨m,f⟩)),
    union_subset h (b.trans sdiff_subset)⟩

theorem lifted_outside (q : #(H ∪ t) = #H + 3) (m : t ∈ A)
    (h : ¬ H ⊆ u) (w : #H + 2 ≤ #(u ∩ (H ∪ t))) :
    Hits (lifted H A B) u := by
  obtain ⟨x,a,b⟩ := not_subset.mp h
  have g : #((H ∪ t) \ u) ≤ 1 := by
    have e := card_sdiff_add_card_inter (H ∪ t) u
    rw [inter_comm (H ∪ t)] at e
    omega
  refine ⟨_,mem_union_right _ (mem_biUnion.mpr ⟨t,m,mem_image_of_mem _ a⟩),?_⟩
  intro y l
  obtain ⟨r,p⟩ := mem_erase.mp l
  exact by_contra fun ng => r (card_le_one.mp g _ (mem_sdiff.mpr ⟨p,ng⟩)
    _ (mem_sdiff.mpr ⟨mem_union_left _ a,b⟩))

end Forests

end Representatives.Positions
