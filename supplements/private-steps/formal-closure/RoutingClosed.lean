module

public import RoutingCharge

/-! A critical group uses every available owner symbol in its words. At most one other symbol may occur, and that symbol cannot belong to another active owner. -/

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

omit r in
theorem Critical.run (h : Critical I L) (_a : z ∈ words L I) :
    Runs I L z := by
  intro B s w
  exact h.linked B s ⟨z,w⟩

theorem single_extra {x : σ} (s : I ⊆ S) (h : Critical I L)
    (a : x ∈ alphabet (words L I)) (b : y ∈ alphabet (words L I))
    (p : ∀ i ∈ I, tag i ≠ x) (q : ∀ i ∈ I, tag i ≠ y) : x = y := by
  by_contra ne
  have t := full_letter_count r s (insert_subset_iff.mpr ⟨a,singleton_subset_iff.mpr b⟩)
    (fun i hi e => (mem_insert.mp e).elim (p i hi) (fun d => q i hi (mem_singleton.mp d)))
  have two : #({x,y} : Finset σ) = 2 := card_eq_two.mpr ⟨x,y,ne,rfl⟩
  rw [two] at t
  obtain ⟨z,hz,_⟩ := mem_alpha.mp a
  have v := alphabet_bound r s hz (h.run hz)
  have f := h.small
  omega

theorem no_outsider (s : I ⊆ S) (h : Critical I L) (si : i ∈ S) (out : i ∉ I) :
    tag i ∉ alphabet (words L I) := by
  intro a
  have miss (j) (hj : j ∈ I) : tag j ≠ tag i :=
    fun e => out ((r.unique _ (s hj) _ si e) ▸ hj)
  have many (j) (hj : j ∈ I) : 2 ≤ #(L j) := by
    apply two_options r (s hj)
    intro e
    obtain ⟨w,hw⟩ := r.live _ (s hj)
    obtain ⟨y,hy,m⟩ := r.single _ (s hj) e _ hw
    have d := r.foreign _ (s hj) y m
    exact d i si (single_extra r s h a (word_sub (mem_words.mpr ⟨_,hj,hw⟩) hy) miss
      (fun l hl => d l (s hl)))
  obtain ⟨z,hz,t⟩ := mem_alpha.mp a
  have b := early_count r s hz (h.run hz) many (singleton_subset_iff.mpr t)
    (fun l hl e => miss l hl (mem_singleton.mp e))
  rw [card_singleton] at b
  have d := h.small
  omega

theorem closed (s : I ⊆ S) (h : Critical I L) (i : ι) (hi : i ∈ S \ I)
    (z : Finset σ) (t : z ∈ L i) : z ∉ words L I := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  exact fun v => no_outsider r s h a b (word_sub v (r.first i a z t))

end PrivateCover.Routing
