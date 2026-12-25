module

public import Donors
import all PrivateDirections

/-! The rich-position bill and its guarantees in every rank at least three. -/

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

variable [Nonempty α]

structure RichBill (k : ℕ) (F M A : Finset (Row α)) : Prop where
  faces : Faces k A
  bound : #A ≤ #(rich k F M) * (k - 1)
  paid : ∀ u ∈ rich k F M, RichPaid k F M u A

theorem RichBill.supply (x : RichBill k F M A) (ht : Target F M t) (miss : ¬ Hits A t)
    (oi : Own k M t u) (b : ¬Sits k F M u) : Supplies k F M t u :=
  (x.paid _ (mem_rich.mpr ⟨oi.1,b⟩)).supply _ ht oi miss

theorem balance {d m n z : ℕ} (a : 3 ≤ k) (s : d ≤ m) (t : n + m + d = z) :
    d*k + m*(k-2) + n*(k-1) ≤ z*(k-1) := by
  have g : d*k = d*(k-1)+d := by rw [← Nat.mul_succ,show (k-1).succ = k by omega]
  have h : m*(k-1) = m*(k-2)+m := by rw [← Nat.mul_succ,show (k-2).succ = k-1 by omega]
  rw [← t,Nat.add_mul,Nat.add_mul]
  omega

theorem Frame.rich_cover (h : Frame k F M) : ∃ A, RichBill k F M A := by
  obtain ⟨D,s⟩ := h.pool
  let H := hard k F M \ D
  let L := (rich k F M \ D) \ H
  have sub : H ⊆ rich k F M \ D := by
    intro u hu
    obtain ⟨a,b⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨(mem_hard.mp a).1,b⟩
  let G := D.biUnion allFaces
  have goodD (u) (e : u ∈ D) := full_cost (h.rep_size (mem_rich.mp (s.sub e)).1)
  have disc (u) : ∃ B, u ∈ H → Faces k B ∧ #B ≤ k - 2 ∧ RichPaid k F M u (B ∪ G) := by
    by_cases e : u ∈ H
    · obtain ⟨v,f,i⟩ := s.pay _ e
      obtain ⟨B,j,l,r⟩ := h.discount i
      exact ⟨B,fun _ => ⟨j,l,r.more (union_subset_union (Subset.refl B) (bundle_sub f))⟩⟩
    exact ⟨∅,fun x => False.elim (e x)⟩
  have reg (u) : ∃ B, u ∈ L → Faces k B ∧ #B ≤ k - 1 ∧ RichPaid k F M u B := by
    by_cases e : u ∈ L
    · obtain ⟨a,b⟩ := mem_sdiff.mp e
      obtain ⟨c,d⟩ := mem_sdiff.mp a
      have n : Normal k F M u := by_contra fun ng =>
        b (mem_sdiff.mpr ⟨mem_hard.mpr ⟨c,ng⟩,d⟩)
      obtain ⟨B,j⟩ := n
      exact ⟨B,fun _ => j⟩
    exact ⟨∅,fun x => False.elim (e x)⟩
  choose B b using disc
  choose C c using reg
  let X := H.biUnion B
  let Y := L.biUnion C
  have b1 : #G ≤ #D*k := bundle_bound (fun _ f => (goodD _ f).2)
  have b2 : #X ≤ #H*(k-2) := bundle_bound (fun _ f => (b _ f).2.1)
  have b3 : #Y ≤ #L*(k-1) := bundle_bound (fun _ f => (c _ f).2.1)
  have e : #L + #H + #D = #(rich k F M) :=
    (congrArg (· + #D) (card_sdiff_add_card_eq_card sub)).trans
      (card_sdiff_add_card_eq_card s.sub)
  refine ⟨G ∪ X ∪ Y,faces_union (faces_union
    (faces_bundle fun _ f => (goodD _ f).1) (faces_bundle fun _ f => (b _ f).1))
    (faces_bundle fun _ f => (c _ f).1),?_,?_⟩
  · have u := card_union_le G X
    have v := card_union_le (G ∪ X) Y
    have l := balance h.rank (show #D ≤ #H from s.cost) e
    omega
  intro u hu
  by_cases z : u ∈ D
  · exact (h.donor (mem_rich.mp hu).1).more
      ((bundle_sub z).trans (subset_union_left.trans subset_union_left))
  by_cases y : u ∈ H
  · exact (b _ y).2.2.more ((union_subset ((bundle_sub y).trans subset_union_right)
      subset_union_left).trans subset_union_left)
  have l : u ∈ L := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,z⟩,y⟩
  exact (c _ l).2.2.more ((bundle_sub l).trans subset_union_right)

end PrivateCover.Full
