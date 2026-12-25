module

public import PrivateDirections

/-! A Hall formulation of the two-slot choice problem. Only the underlying three symbols are used as vertices. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Routing
open Finset
open scoped Classical
set_option autoImplicit false

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  {S I J K : Finset ι} {i j l : ι} {L : ι → Finset (Finset σ)}
  {V B : Finset (Finset σ)} {z w : Finset σ} {y : σ}
  {tag : ι → σ} {bad : ι → ι → Finset σ → Prop}
  {paint : ι → Finset σ → σ → Bool} {mark : ι → σ → Prop}

def words (L : ι → Finset (Finset σ)) (I : Finset ι) := I.biUnion L

def alphabet (V : Finset (Finset σ)) := V.biUnion id

structure Rules (S : Finset ι) (L : ι → Finset (Finset σ)) (tag : ι → σ)
    (bad : ι → ι → Finset σ → Prop) (paint : ι → Finset σ → σ → Bool)
    (mark : ι → σ → Prop) : Prop where
  live : ∀ i ∈ S, (L i).Nonempty
  unique : ∀ i ∈ S, ∀ j ∈ S, tag i = tag j → i = j
  size : ∀ i ∈ S, ∀ z ∈ L i, #z = 3
  first : ∀ i ∈ S, ∀ z ∈ L i, tag i ∈ z
  share : ∀ i ∈ S, ∀ z ∈ L i, ∀ w ∈ L i, 2 ≤ #(z ∩ w)
  symm : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ L i, z ∈ L j → bad i j z → bad j i z
  triangle : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → i ≠ l → j ≠ l →
    ∀ z ∈ L i, z ∈ L j → z ∈ L l → bad i j z → bad i l z → ¬ bad j l z
  foreign : ∀ i ∈ S, ∀ y, mark i y → ∀ j ∈ S, tag j ≠ y
  single : ∀ i ∈ S, #(L i) = 1 → ∀ z ∈ L i, ∃ y ∈ z, mark i y
  fixed : ∀ i ∈ S, ∀ z ∈ L i, ∀ w ∈ L i, ∀ y ∈ z, y ∈ w → paint i z y = paint i w y
  contact : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ L i, z ∈ L j → i ≠ j → bad i j z →
    ∀ y ∈ z, tag i ≠ y → tag j ≠ y → paint i z y = paint j z y
  forced : ∀ i ∈ S, ∀ j ∈ S, #(L i) = 1 → #(L j) = 1 → ∀ z ∈ L i, ∀ w ∈ L j,
    ∀ y, mark i y → mark j y → paint i z y = paint j w y → i = j

def Meets (I : Finset ι) (L : ι → Finset (Finset σ))
    (bad : ι → ι → Finset σ → Prop) (f : ι → Finset σ) :=
  (∀ i ∈ I, f i ∈ L i) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i = f j → ¬ bad i j (f i)

def Sparse (I : Finset ι) (L : ι → Finset (Finset σ)) :=
  ∀ J ⊆ I, #J ≤ #(words L J)

structure Critical (I : Finset ι) (L : ι → Finset (Finset σ)) : Prop where
  small : #(words L I) < #I
  proper : ∀ J ⊆ I, J ≠ I → #J ≤ #(words L J)

def Linked (I : Finset ι) (L : ι → Finset (Finset σ)) :=
  ∀ B ⊆ words L I, B.Nonempty → B ≠ words L I →
    ∃ i ∈ I, ∃ z ∈ L i, ∃ w ∈ L i, z ∈ B ∧ w ∉ B

omit [DecidableEq ι] in
theorem mem_words : z ∈ words L I ↔ ∃ i ∈ I, z ∈ L i := mem_biUnion

omit [DecidableEq ι] in
theorem mem_alpha : y ∈ alphabet V ↔ ∃ z ∈ V, y ∈ z := mem_biUnion

omit [DecidableEq ι] in
theorem words_mono (s : J ⊆ I) : words L J ⊆ words L I := by
  intro z hz
  obtain ⟨i,hi,t⟩ := mem_words.mp hz
  exact mem_words.mpr ⟨i,s hi,t⟩

omit [DecidableEq ι] in
theorem alpha_mono (s : B ⊆ V) : alphabet B ⊆ alphabet V := by
  intro y hy
  obtain ⟨z,hz,t⟩ := mem_alpha.mp hy
  exact mem_alpha.mpr ⟨z,s hz,t⟩

omit [DecidableEq ι] in
theorem word_sub (hz : z ∈ V) : z ⊆ alphabet V := fun _ hy => mem_alpha.mpr ⟨z,hz,hy⟩

end PrivateCover.Routing
