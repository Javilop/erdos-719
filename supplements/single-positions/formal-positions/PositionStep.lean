module

public import PositionSharpStart
public import Mathlib.Data.Finset.Max

/-! Splitting a simple incidence. The old row x+U becomes y+U. The two new rows share D, and have one connector and one private point each. -/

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

namespace Sharp

def fork (D : Row α) (x a : α) := insert x (insert a D)

def mid (R : Family α) (U D : Row α) (y b : α) :=
  insert (fork D y b) (join R U y)

def extend (R : Family α) (U : Row α) (x : α) (D : Row α) (y a b : α) :=
  join (mid R U D y b) (insert a D) x

structure Step (R : Family α) (U : Row α) (x : α) (D : Row α) (y a b : α) : Prop where
  old : Chain R U x
  fresh : y ∉ ground (join R U x)
  pair : #D = 2
  left : a ∉ D
  right : b ∉ D
  ne : a ≠ b
  free : Disjoint (insert a (insert b D)) (insert y (ground (join R U x)))

theorem ground_insert (R : Family α) (t : Row α) : ground (insert t R) = t ∪ ground R :=
  by unfold ground;rw [biUnion_insert];rfl

theorem Chain.step {R : Family ℕ} {U : Row ℕ} {x : ℕ} (h : Chain R U x) :
    ∃ D y a b, Step R U x D y a b := by
  let V := ground (join R U x)
  let m := (insert 0 V).max' (insert_nonempty _ _)
  have f : ∀ i ∈ V, i ≤ m := fun _ h => le_max' _ _ (mem_insert_of_mem h)
  refine ⟨{m+1,m+2},m+3,m+4,m+5,h,fun u => ?_,card_pair_eq_two_iff.mpr (by omega),
    ?_,?_,by omega,?_⟩
  · have := f _ u
    omega
  · simp only [mem_insert,mem_singleton]
    omega
  · simp only [mem_insert,mem_singleton]
    omega
  apply disjoint_left.mpr
  intro i g l
  simp only [mem_insert,mem_singleton] at g
  rcases mem_insert.mp l with e | e
  · omega
  have := f _ e
  omega

theorem Step.root (_h : Step R U x D y a b) : x ∈ ground (join R U x) :=
  in_ground (mem_insert_self _ _) (mem_insert_self _ _)

theorem Step.tail (_h : Step R U x D y a b) : U ⊆ ground (join R U x) :=
  (subset_insert _ _).trans (in_ground (mem_insert_self _ _))

theorem Step.old_sub (_h : Step R U x D y a b) : ground R ⊆ ground (join R U x) := by
  rw [join,ground_insert]
  exact subset_union_right

theorem Step.xy (h : Step R U x D y a b) : x ≠ y := fun e => h.fresh (e ▸ h.root)

theorem Step.base_sub (h : Step R U x D y a b) :
    ground (join R U y) ⊆ insert y (ground (join R U x)) := by
  rw [join,ground_insert]
  exact union_subset (insert_subset_insert _ h.tail) (h.old_sub.trans (subset_insert _ _))

theorem Step.apart (h : Step R U x D y a b) :
    Disjoint (insert a (insert b D)) (ground (join R U y)) :=
  Disjoint.mono_right h.base_sub h.free

theorem Step.left_set (h : Step R U x D y a b) :
    Disjoint (insert a D) (ground (join R U y)) :=
  Disjoint.mono_left (insert_subset_insert _ (subset_insert _ _)) h.apart

theorem Step.right_set (h : Step R U x D y a b) :
    Disjoint (insert b D) (ground (join R U y)) :=
  Disjoint.mono_left (subset_insert _ _) h.apart

theorem Step.root_new (h : Step R U x D y a b) : x ∈ ground (join R U y) :=
  by rw [join,ground_insert];exact mem_union_right _ h.old.used

theorem Step.top_new (_h : Step R U x D y a b) : y ∈ ground (join R U y) :=
  in_ground (mem_insert_self _ _) (mem_insert_self _ _)

end Sharp

end Representatives.Positions
