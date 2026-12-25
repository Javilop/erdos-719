module

public import RoutingGrowth

/-! Each incident owner contributes one distinct letter. Untagged letters consume the remaining capacity of the alphabet. -/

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

omit [DecidableEq ι] in
theorem hit_large (a : B ⊆ words L I) (b : #B+1 = #(words L I)) (s : i ∈ I)
    (many : 2 ≤ #(L i)) : i ∈ near I L B := by
  apply mem_near.mpr
  refine ⟨s,?_⟩
  by_contra! no
  have v : L i ⊆ words L I \ B := fun z hz =>
    mem_sdiff.mpr ⟨mem_words.mpr ⟨i,s,hz⟩,no z hz⟩
  have c := card_le_card v
  have d := card_sdiff_add_card_eq_card a
  omega

variable {E : Finset σ} {x : σ} (r : Rules S L tag bad paint mark)
include r

omit [DecidableEq ι] in
theorem letter_count (s : I ⊆ S) (hit : ∀ i ∈ I, i ∈ near I L B)
    (inB : E ⊆ alphabet B) (no : ∀ i ∈ I, tag i ∉ E) :
    #I + #E ≤ #(alphabet B) := by
  have a : I.image tag ⊆ alphabet B := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨_,z,hz,t⟩ := mem_near.mp (hit i hi)
    exact word_sub t (r.first i (s hi) z hz)
  have d : Disjoint (I.image tag) E := by
    apply disjoint_left.mpr
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact no i hi
  have e := card_le_card (union_subset a inB)
  rwa [card_union_of_disjoint d,card_image_of_injOn (fun i hi j hj =>
    r.unique i (s hi) j (s hj))] at e

omit [DecidableEq ι] in
theorem full_letter_count (s : I ⊆ S) (inB : E ⊆ alphabet (words L I))
    (no : ∀ i ∈ I, tag i ∉ E) : #I + #E ≤ #(alphabet (words L I)) := by
  apply letter_count r s _ inB no
  intro i hi
  obtain ⟨v,hv⟩ := r.live i (s hi)
  exact mem_near.mpr ⟨hi,v,hv,mem_words.mpr ⟨i,hi,hv⟩⟩

omit [DecidableEq ι] in
theorem two_options (si : i ∈ S) (f : #(L i) ≠ 1) : 2 ≤ #(L i) := by
  have a := card_pos.mpr (r.live i si)
  omega

omit [DecidableEq ι] in
theorem early_count (s : I ⊆ S) (a : z ∈ words L I) (h : Runs I L z)
    (many : ∀ i ∈ I, 2 ≤ #(L i)) (inB : E ⊆ z) (no : ∀ i ∈ I, tag i ∉ E) :
    #I + #E ≤ #(words L I)+1 := by
  obtain ⟨i,hi,_⟩ := mem_words.mp a
  have v : L i ⊆ words L I := fun w hw => mem_words.mpr ⟨i,hi,hw⟩
  obtain ⟨B,sub,b,y,c⟩ := penultimate r s a h ((many i hi).trans (card_le_card v))
  exact (letter_count r s (fun j hj => hit_large sub y hj (many j hj))
    (inB.trans (word_sub b)) no).trans c

theorem near_letters (s : I ⊆ S) (h : Critical I L)
    (a : B ⊆ words L I) (v : y ∈ alphabet B) (no : ∀ i ∈ I, tag i ≠ y) :
    #B+2 ≤ #(alphabet B) := by
  have l := near_sub (I := I) (L := L) (B := B)
  have e := letter_count r (l.trans s) (B := B) (fun i hi => by
    obtain ⟨_,w,x,t⟩ := mem_near.mp hi
    exact mem_near.mpr ⟨hi,w,x,t⟩) (singleton_subset_iff.mpr v)
    (fun i hi e => no i (l hi) (mem_singleton.mp e))
  obtain ⟨z,hz,_⟩ := mem_alpha.mp v
  rw [card_singleton] at e
  have q := h.near_count a ⟨z,hz⟩
  omega

end PrivateCover.Routing
