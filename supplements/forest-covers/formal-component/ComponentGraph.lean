module

public import ComponentHall

/-! Components of the maximum packing are formed by joining rows which meet in exactly two points. Connectedness is expressed by the cut criterion. -/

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

def PairEdge (t u : Row α) := #(t ∩ u) = 2

def ClosedRows (A B : Family α) := ∀ t ∈ B, ∀ u ∈ A, PairEdge t u → u ∈ B

structure Component (A B : Family α) : Prop where
  subset : B ⊆ A
  some : B.Nonempty
  connected : ConnectedBy PairEdge B
  closed : ClosedRows A B

def ComponentSize (A : Family α) := ∀ B, Component A B → 2 * #B ≤ #(ground B)

theorem PairEdge.symm (h : PairEdge t u) : PairEdge u t := by
  rwa [PairEdge,inter_comm]

theorem ClosedRows.chain (a : ClosedRows A B) (d : ClosedRows B C) (k : C ⊆ B) :
    ClosedRows A C := by
  intro t i u j e
  have b := a _ (k i) _ j e
  exact d t i u b e

theorem ClosedRows.compl (a : ClosedRows A B) : ClosedRows A (A \ B) := by
  intro t m u l e
  exact mem_sdiff.mpr ⟨l,fun h => (mem_sdiff.mp m).2 (a _ h _ (mem_sdiff.mp m).1 e.symm)⟩

theorem component_some (h : A.Nonempty) : ∃ B, Component A B := by
  let L := A.powerset.filter fun B => B.Nonempty ∧ ClosedRows A B
  have p : L.Nonempty :=
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h,fun _ _ _ a _ => a⟩⟩
  obtain ⟨B,m,f⟩ := exists_minimal p
  obtain ⟨s,a,b⟩ := mem_filter.mp m
  have d := mem_powerset.mp s
  refine ⟨B,d,a,?_,b⟩
  intro C k l
  by_contra ng
  apply k.2
  refine f (mem_filter.mpr ⟨mem_powerset.mpr (k.1.trans d),l,?_⟩) k.1
  intro t i u j e
  by_contra r
  exact ng ⟨t,i,u,mem_sdiff.mpr ⟨b _ (k.1 i) _ j e,r⟩,e⟩

theorem ComponentSize.sub (d : ComponentSize A) (m : B ⊆ A) (a : ClosedRows A B) :
    ComponentSize B := by
  intro C h
  exact d _ ⟨h.subset.trans m,h.some,h.connected,a.chain h.closed h.subset⟩

theorem touch_pair (o : ∀ t ∈ F, #t = 4) (l : Packing A)
    (a : t ∈ A) (b : u ∈ A) (n : t ≠ u) (c : v ∈ F)
    (r : Touch v t) (s : Touch v u) : PairEdge t u := by
  have d : v ∩ t ⊆ (t ∩ u) ∪ (v \ u) := by
    intro x h
    obtain ⟨i,j⟩ := mem_inter.mp h
    by_cases q : x ∈ u
    · exact mem_union_left _ (mem_inter.mpr ⟨j,q⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨i,q⟩)
  have f := (card_le_card d).trans (card_union_le _ _)
  have g := s.one (o _ c)
  have k := l t a u b n
  unfold PairEdge
  unfold Touch at r
  unfold Avoid at k
  omega

end Representatives.Positions
