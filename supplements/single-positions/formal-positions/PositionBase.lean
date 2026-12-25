module

public import RepApplication

/-! The expansion hypotheses involve singles alone. The use set of a point records exactly the rows in which it occurs. -/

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

def ground (A : Family α) := A.biUnion id

def uses (A : Family α) (x : α) := A.filter fun t => x ∈ t

def uniquePts (A : Family α) := (ground A).filter fun x => #(uses A x) = 1

def frequent (A : Family α) := (ground A).filter fun x => 3 ≤ #(uses A x)

def solo (A : Family α) (t : Row α) := t ∩ uniquePts A

def Reduced (A : Family α) := ∀ t ∈ A, #(solo A t) ≤ 1

def Expands (A : Family α) := ∀ B ⊆ A, 5 * #B ≤ 2 * #(ground B)

def Good (A : Family α) := ∃ mark, Marks A mark ∧ NoRecip A mark

structure Uniform (A : Family α) : Prop where
  size : ∀ t ∈ A, #t = 4
  apart : Packing A

theorem input_uniform (p : Input F A J) : Uniform A := ⟨fun _ h => p.attach.four h,p.ss⟩

theorem Uniform.shrink (p : Uniform A) (s : B ⊆ A) : Uniform B :=
  ⟨fun _ h => p.size _ (s h),fun _ h _ j => p.apart _ (s h) _ (s j)⟩

theorem Expands.shrink (p : Expands A) (s : B ⊆ A) : Expands B :=
  fun _ h => p _ (h.trans s)

theorem mem_ground : x ∈ ground A ↔ ∃ t ∈ A, x ∈ t := mem_biUnion

theorem in_ground (h : t ∈ A) : t ⊆ ground A := fun _ l => mem_ground.mpr ⟨_,h,l⟩

theorem mem_uses : t ∈ uses A x ↔ t ∈ A ∧ x ∈ t := mem_filter

theorem used (m : x ∈ ground A) : 0 < #(uses A x) := by
  obtain ⟨t,a,b⟩ := mem_ground.mp m
  exact card_pos.mpr ⟨t,mem_uses.mpr ⟨a,b⟩⟩

theorem mem_unique : x ∈ uniquePts A ↔ x ∈ ground A ∧ #(uses A x) = 1 := mem_filter

theorem mem_frequent : x ∈ frequent A ↔ x ∈ ground A ∧ 3 ≤ #(uses A x) := mem_filter

theorem mem_solo : x ∈ solo A t ↔ x ∈ t ∧ x ∈ uniquePts A := mem_inter

theorem solo_away (m : t ∈ A) (l : u ∈ A) (n : t ≠ u) : Disjoint (solo A t) u := by
  apply disjoint_left.mpr
  intro x i j
  obtain ⟨v,d⟩ := mem_solo.mp i
  exact n (card_le_one.mp (mem_unique.mp d).2.le _ (mem_uses.mpr ⟨m,v⟩) _ (mem_uses.mpr ⟨l,j⟩))

theorem shared (m : t ∈ A) (l : x ∈ t \ solo A t) : 2 ≤ #(uses A x) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp l
  have v := in_ground m a
  have e := used v
  by_contra ng
  exact b (mem_solo.mpr ⟨a,mem_unique.mpr ⟨v,by omega⟩⟩)

end Representatives.Positions
