module

public import UniqueShapes
import all PrivateDirections

/-! A disjoint partition of the maximum packing into closed pieces of the six possible forms. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

variable [Nonempty α] {Y : Scene 4 F M}


abbrev Piece (α : Type*) := Finset (Row α)

structure Division (Y : Scene 4 F M) (I : Piece α) (B : Finset (Piece α)) : Prop where
  shape : ∀ C ∈ B, Shape4 Y C
  live : ∀ C ∈ B, C.Nonempty
  inside : ∀ C ∈ B, C ⊆ I
  closed : ∀ C ∈ B, Closed Y C
  cover : ∀ u ∈ I, ∃ C ∈ B, u ∈ C
  separate : ∀ C ∈ B, ∀ D ∈ B, C ≠ D → Disjoint C D

theorem divide (o : Opt F M) (s : I ⊆ M) (k : Closed Y I) :
    ∃ B, Division Y I B := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases g : I.Nonempty
    swap
    · refine ⟨∅,?_⟩
      rw [not_nonempty_iff_eq_empty.mp g]
      constructor <;> simp
    obtain ⟨C,c,l,m,n⟩ := piece o s k g
    have d : I \ C ⊂ I := by
      obtain ⟨u,i⟩ := l
      exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (c i))).2 i⟩
    have y : Closed Y (I \ C) := by
      intro u a v e
      obtain ⟨h,z⟩ := mem_sdiff.mp a
      exact mem_sdiff.mpr ⟨k _ h _ e,fun f => z (m _ f _ e.swap)⟩
    obtain ⟨B,h⟩ := ih _ d (sdiff_subset.trans s) y
    refine ⟨insert C B,?_,?_,?_,?_,?_,?_⟩
    · intro r hr
      rcases mem_insert.mp hr with rfl | i
      · exact n
      exact h.shape _ i
    · intro r hr
      rcases mem_insert.mp hr with rfl | i
      · exact l
      exact h.live _ i
    · intro r hr
      rcases mem_insert.mp hr with rfl | i
      · exact c
      exact (h.inside _ i).trans sdiff_subset
    · intro r hr
      rcases mem_insert.mp hr with rfl | i
      · exact m
      exact h.closed _ i
    · intro u e
      by_cases a : u ∈ C
      · exact ⟨_,mem_insert_self _ _,a⟩
      obtain ⟨R,j,b⟩ := h.cover _ (mem_sdiff.mpr ⟨e,a⟩)
      exact ⟨_,mem_insert_of_mem j,b⟩
    intro R hr S hs e
    rcases mem_insert.mp hr with rfl | i <;> rcases mem_insert.mp hs with rfl | j
    · exact False.elim (e rfl)
    · exact disjoint_left.mpr fun _ x z => (mem_sdiff.mp (h.inside _ j z)).2 x
    · exact disjoint_left.mpr fun _ x z => (mem_sdiff.mp (h.inside _ i x)).2 z
    exact h.separate _ i _ j e

variable {B' : Finset (Piece α)}

theorem division (o : Opt F M) (Y : Scene 4 F M) : ∃ B, Division Y M B :=
  divide o (Subset.refl _) (fun _ _ _ a => a.v_mem)

theorem Division.whole (h : Division Y I B') : B'.biUnion id = I := by
  ext u
  rw [mem_biUnion]
  exact ⟨fun ⟨_,i,j⟩ => h.inside _ i j,h.cover u⟩

theorem Division.count (h : Division Y I B') : ∑ C ∈ B', #C = #I := by
  have eq : #(B'.biUnion id) = ∑ C ∈ B', #C :=
    card_biUnion (fun _ i _ j => h.separate _ i _ j)
  rw [h.whole] at eq
  exact eq.symm

end PrivateCover.Full.Unique
