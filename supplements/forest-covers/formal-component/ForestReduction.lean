module

public import ForestLists

/-! The neighborhood form of a reduction in any rank. Iterating reductions is proved by induction over the residual family. -/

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

def Sets (n : ℕ) (F : Family α) := ∀ t ∈ F, #t = n

def SeparatedRows (n : ℕ) (A : Family α) :=
  ∀ t ∈ A, ∀ u ∈ A, t ≠ u → #(t ∩ u) < n

def Neighbour (n : ℕ) (A : Family α) (t : Row α) :=
  ∃ u ∈ A, n ≤ #(t ∩ u)

def Reduction (n : ℕ) (F : Family α) :=
  ∃ A ⊆ F, A.Nonempty ∧ SeparatedRows n A ∧
    ∃ B, Sets n B ∧ #B ≤ n * #A ∧ ∀ t ∈ F, Neighbour n A t → Hits B t

def Joint (n : ℕ) (F : Family α) :=
  ∃ A ⊆ F, SeparatedRows n A ∧
    ∃ B, Sets n B ∧ #B ≤ n * #A ∧ ∀ t ∈ F, Hits B t

def residual (n : ℕ) (F A : Family α) := F.filter fun t => ¬Neighbour n A t

theorem mem_residual : t ∈ residual n F A ↔ t ∈ F ∧ ¬Neighbour n A t := mem_filter

theorem Sets.removed (o : Sets (n + 1) F) (a : A ⊆ F) (h : t ∈ A) :
    t ∉ residual n F A := fun m =>
  (mem_residual.mp m).2 ⟨_,h,by rw [inter_self,o _ (a h)];omega⟩

theorem residual_bound (m : t ∈ residual n F A) (a : u ∈ A) :
    #(t ∩ u) < n := Nat.lt_of_not_ge (fun h => (mem_residual.mp m).2 ⟨u,a,h⟩)

theorem residual_packing (h : SeparatedRows n A) (b : B ⊆ residual n F A)
    (k : SeparatedRows n B) : SeparatedRows n (A ∪ B) := by
  intro t m u a q
  rcases mem_union.mp m with i | i <;> rcases mem_union.mp a with j | j
  · exact h t i u j q
  · rw [inter_comm]
    exact residual_bound (b j) i
  · exact residual_bound (b i) j
  exact k t i u j q

theorem combine (o : Sets (n + 1) F) (a : A ⊆ F) (p : SeparatedRows n A)
    (d : Sets n C) (k : #C ≤ n * #A) (s : ∀ t ∈ F, Neighbour n A t → Hits C t)
    (r : Joint n (residual n F A)) : Joint n F := by
  obtain ⟨B,b,q,D,v,l,u⟩ := r
  have f := show residual n F A ⊆ F from filter_subset _ _
  have g : Disjoint A B := disjoint_left.mpr fun _ m h => o.removed a m (b h)
  refine ⟨A ∪ B,union_subset a (b.trans f),residual_packing p b q,C ∪ D,?_,?_,?_⟩
  · exact fun _ m => (mem_union.mp m).elim (d _) (v _)
  · rw [card_union_of_disjoint g,Nat.mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add k l)
  intro t m
  by_cases w : Neighbour n A t
  · exact (s t m w).mono subset_union_left
  exact (u _ (mem_residual.mpr ⟨m,w⟩)).mono subset_union_right

theorem reductions_suffice (o : Sets (n + 1) F)
    (s : ∀ A ⊆ F, A.Nonempty → Reduction n A) : Joint n F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases q : F.Nonempty
    swap
    · exact ⟨∅,empty_subset _,by simp [SeparatedRows],∅,by simp [Sets],by simp,
        fun t h => False.elim (q ⟨t,h⟩)⟩
    obtain ⟨A,a,⟨t,m⟩,p,C,d,k,v⟩ := s F (Subset.refl _) q
    have e : residual n F A ⊂ F :=
      (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨_,a m,o.removed a m⟩
    exact combine o a p d k v (ih _ e (fun _ x => o _ (e.1 x)) (fun _ x => s _ (x.trans e.1)))

theorem Joint.bound (h : Joint 3 F) : coverNumber F ≤ 3 * packingNumber F := by
  obtain ⟨A,a,p,C,d,k,v⟩ := h
  have l : Packing A := fun _ i _ j n => Nat.le_of_lt_succ (p _ i _ j n)
  have f : Covers F C := ⟨d,v⟩
  exact (cover_le f).trans (k.trans (Nat.mul_le_mul_left _ (packing_le a l)))

end Forests

end Representatives.Positions
