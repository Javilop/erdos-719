module

public import RoutingCount

/-! Simultaneous choices by repeatedly extracting a minimal deficient family, with no graph orientation theorem needed. -/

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

variable (r : Rules S L tag bad paint mark)

include r

theorem choose_in (s : I ⊆ S) : ∃ f, Meets I L bad f := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases o : Sparse I L
    · exact sparse_choice o bad
    obtain ⟨J,sub,h⟩ := critical_exists o
    have js := sub.trans s
    obtain ⟨g,good,u⟩ := critical_choice r js h
    have lt : I \ J ⊂ I := by
      obtain ⟨l,t⟩ := card_pos.mp (Nat.zero_lt_of_lt h.small)
      exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (sub t))).2 t⟩
    obtain ⟨f,ok,v⟩ := ih _ lt (sdiff_subset.trans s)
    let w (i : ι) := if i ∈ J then g i else f i
    have left (i) (t : i ∈ J) : w i = g i := ite_eq_left t
    have right (i) (t : i ∉ J) : w i = f i := ite_eq_right t
    have no (i) (hi : i ∈ I) (t : i ∉ J) : f i ∉ words L J :=
      closed r js h _ (mem_sdiff.mpr ⟨s hi,t⟩) _ (ok i (mem_sdiff.mpr ⟨hi,t⟩))
    refine ⟨w,?_,?_⟩
    · intro i hi
      by_cases t : i ∈ J
      · rw [left i t];exact good _ t
      rw [right i t];exact ok i (mem_sdiff.mpr ⟨hi,t⟩)
    intro i hi j hj ne eq
    by_cases x : i ∈ J <;> by_cases y : j ∈ J
    · rw [left _ x,left _ y] at eq
      rw [left _ x]
      exact u _ x _ y ne eq
    · rw [left _ x,right _ y] at eq
      exact False.elim (no _ hj y (eq ▸ mem_words.mpr ⟨i,x,good _ x⟩))
    · rw [right _ x,left _ y] at eq
      exact False.elim (no _ hi x (eq.symm ▸ mem_words.mpr ⟨j,y,good _ y⟩))
    rw [right _ x,right _ y] at eq
    rw [right _ x]
    exact v _ (mem_sdiff.mpr ⟨hi,x⟩) _ (mem_sdiff.mpr ⟨hj,y⟩) ne eq

theorem simultaneous : ∃ f, Meets S L bad f := choose_in r (Subset.refl _)

end PrivateCover.Routing
