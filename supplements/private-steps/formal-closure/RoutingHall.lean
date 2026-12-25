module

public import RoutingData
public import Mathlib.Data.Finset.Max

/-! Hall's theorem and minimal deficient sets of owners. -/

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

theorem sparse_choice (h : Sparse I L) (bad : ι → ι → Finset σ → Prop) :
    ∃ f, Meets I L bad f := by
  let L' (i : I) := L i
  have hall (B : Finset I) : #B ≤ #(B.biUnion L') := by
    have e : B.image Subtype.val ⊆ I := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    have b := h _ e
    rw [card_image_of_injective _ Subtype.val_injective,words,image_biUnion] at b
    exact b
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' L').mp hall
  let g (i : ι) := if hi : i ∈ I then f ⟨i,hi⟩ else ∅
  have eq (i) (hi : i ∈ I) : g i = f ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨g,fun i hi => (eq i hi).symm ▸ mem ⟨i,hi⟩,?_⟩
  intro i hi j hj ne same _
  rw [eq i hi,eq j hj] at same
  exact ne (congrArg Subtype.val (inj same))

omit [DecidableEq ι] in
theorem critical_exists (h : ¬Sparse S L) : ∃ I ⊆ S, Critical I L := by
  unfold Sparse at h
  push Not at h
  obtain ⟨T,ts,t⟩ := h
  let A := S.powerset.filter fun J => #(words L J) < #J
  have a : T ∈ A := mem_filter.mpr ⟨mem_powerset.mpr ts,t⟩
  obtain ⟨I,hi,minimal⟩ := A.exists_min_image card ⟨T,a⟩
  obtain ⟨e,q⟩ := mem_filter.mp hi
  have s := mem_powerset.mp e
  refine ⟨I,s,q,?_⟩
  intro J ji ne
  by_contra! no
  have b := minimal J (mem_filter.mpr ⟨mem_powerset.mpr (ji.trans s),no⟩)
  exact ne (eq_of_subset_of_card_le ji b)

theorem Critical.excess (h : Critical I L) : #I = #(words L I)+1 := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt h.small)
  have f := h.proper _ (erase_subset i I) (fun e => notMem_erase i I (e.symm ▸ hi))
  have b := f.trans (card_le_card (words_mono (erase_subset i I)))
  have a := card_erase_add_one hi
  have c := h.small
  omega

def near (I : Finset ι) (L : ι → Finset (Finset σ)) (B : Finset (Finset σ)) :=
  I.filter fun i => ∃ z ∈ L i, z ∈ B

omit [DecidableEq ι] in
theorem mem_near : i ∈ near I L B ↔ i ∈ I ∧ ∃ z ∈ L i, z ∈ B := mem_filter

omit [DecidableEq ι] in
theorem near_sub : near I L B ⊆ I := filter_subset _ _

theorem far_sub : words L (I \ near I L B) ⊆ words L I \ B := by
  intro w hw
  obtain ⟨i,hi,s⟩ := mem_words.mp hw
  obtain ⟨hi,v⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨mem_words.mpr ⟨i,hi,s⟩,fun e => v (mem_near.mpr ⟨hi,w,s,e⟩)⟩

theorem Critical.near_count (h : Critical I L) (s : B ⊆ words L I) (b : B.Nonempty) :
    #B < #(near I L B) := by
  have ne : I \ near I L B ≠ I := by
    intro e
    obtain ⟨z,hz⟩ := b
    obtain ⟨i,hi,x⟩ := mem_words.mp (s hz)
    exact (mem_sdiff.mp (show i ∈ I \ near I L B by rwa [e])).2 (mem_near.mpr ⟨hi,z,x,hz⟩)
  have b := (h.proper _ sdiff_subset ne).trans (card_le_card (far_sub (I := I) (L := L) (B := B)))
  have f := card_sdiff_add_card_eq_card s
  have e := card_sdiff_add_card_eq_card (near_sub (I := I) (L := L) (B := B))
  have d := h.small
  omega

end PrivateCover.Routing
