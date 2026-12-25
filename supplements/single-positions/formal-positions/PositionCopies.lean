module

public import PositionHall
public import Mathlib.Data.Fintype.Prod

/-! The Hall threshold for disjoint two-sets. Two copies of each row must be matched to distinct points. This also handles a forbidden common point. -/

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

variable {mask : Row α → Row α}

abbrev Copy (A : Family α) := {t // t ∈ A} × Bool

def rowOf {A : Family α} (z : Copy A) := z.1.val

theorem copy_count (X : Finset (Copy A)) : #X ≤ 2 * #(X.image rowOf) := by
  let Y := X.image rowOf
  have v : #X ≤ #(Y ×ˢ ({false,true} : Finset Bool)) := by
    refine card_le_card_of_injOn (fun z => (rowOf z,z.2)) ?_ ?_
    · intro z i
      exact mem_product.mpr ⟨mem_image_of_mem rowOf i,by cases z.2 <;> simp⟩
    intro z _ w _ e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun p : Row α × Bool => p.2) e)
  rw [card_product,Nat.mul_comm] at v
  exact v.trans (Nat.mul_le_mul_right _ card_le_two)

theorem copy_hall (d : ∀ B ⊆ A, 2 * #B ≤ #(B.biUnion mask)) :
    ∃ f : Copy A → α, Function.Injective f ∧ ∀ z, f z ∈ mask (rowOf z) := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun z : Copy A => mask (rowOf z))).mp
  intro X
  have v : X.image rowOf ⊆ A := by
    intro t h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact z.1.property
  refine (copy_count X).trans ((d _ v).trans (card_le_card ?_))
  intro x h
  obtain ⟨t,i,j⟩ := mem_biUnion.mp h
  obtain ⟨z,l,rfl⟩ := mem_image.mp i
  exact mem_biUnion.mpr ⟨_,l,j⟩

theorem masked_marks (s : ∀ t ∈ A, mask t ⊆ t) (d : ∀ B ⊆ A, 2 * #B ≤ #(B.biUnion mask)) :
    ∃ mark, Marks A mark ∧ ∀ t ∈ A, mark t ⊆ mask t := by
  obtain ⟨f,i,j⟩ := copy_hall d
  let p := fun t => if h : t ∈ A then ({f (⟨t,h⟩,false),f (⟨t,h⟩,true)} : Row α) else ∅
  have k : ∀ t ∈ A, p t ⊆ mask t := by
    intro t h
    rw [show p t = _ from dite_eq_left h]
    exact insert_subset (j _) (singleton_subset_iff.mpr (j _))
  refine ⟨p,⟨fun _ h => (k _ h).trans (s _ h),?_,?_⟩,k⟩
  · intro t h
    rw [show p t = _ from dite_eq_left h]
    exact card_pair_eq_two_iff.mpr (fun e => Bool.false_ne_true (congrArg Prod.snd (i e)))
  intro t h u l n
  apply disjoint_left.mpr
  intro x a b
  rw [show p t = _ from dite_eq_left h,mem_insert,mem_singleton] at a
  rw [show p u = _ from dite_eq_left l,mem_insert,mem_singleton] at b
  rcases a with rfl | rfl <;> rcases b with e | e <;>
    exact n (congrArg rowOf (i e))

theorem disjoint_iff :
    (∃ mark, Marks A mark) ↔ ∀ B ⊆ A, 2 * #B ≤ #(ground B) := by
  constructor
  · rintro ⟨f,m⟩ B s
    have d : (B : Set (Row α)).PairwiseDisjoint f := fun _ h _ i => m.apart _ (s h) _ (s i)
    have v : B.biUnion f ⊆ ground B := by
      intro x j
      obtain ⟨t,a,b⟩ := mem_biUnion.mp j
      exact in_ground a (m.subset _ (s a) b)
    have c := card_le_card v
    rwa [card_biUnion d,sum_const_nat (fun _ e => m.size _ (s e)),Nat.mul_comm] at c
  intro d
  obtain ⟨f,m,_⟩ := masked_marks (mask := id) (fun _ _ => Subset.refl _) d
  exact ⟨_,m⟩

end Representatives.Positions
