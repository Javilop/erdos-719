module

public import RoutingClosed

/-! Two compatible choices at a common word suffice to repair a deficient group. Removing the two owners and the word leaves a Hall family. -/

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

theorem repair_hall (s : I ⊆ S) (h : Critical I L)
    (a : i ∈ I) (b : j ∈ I) (d : i ≠ j) (p : z ∈ L i) (q : z ∈ L j) :
    Sparse (I \ {i,j}) (cut L z) := by
  by_contra ng
  obtain ⟨K,kt,f⟩ := critical_exists ng
  have ki : K ⊆ I := kt.trans sdiff_subset
  have ks := ki.trans s
  have missing (l) (hl : l ∈ K) : l ∉ ({i,j} : Finset ι) := (mem_sdiff.mp (kt hl)).2
  have ne : K ≠ I := fun e => missing i (e.symm ▸ a) (mem_insert_self _ _)
  have size := h.proper K ki ne
  obtain ⟨hz,c⟩ := cut_size f size
  have run := cut_runs f size
  let E : Finset σ := {tag i,tag j}
  have e : #E = 2 := card_eq_two.mpr ⟨_,_,fun x => d (r.unique _ (s a) _ (s b) x),rfl⟩
  have inside : E ⊆ z := insert_subset_iff.mpr ⟨r.first _ (s a) _ p,
    singleton_subset_iff.mpr (r.first _ (s b) _ q)⟩
  have no (l) (hl : l ∈ K) : tag l ∉ E := by
    intro w
    apply missing l hl
    exact mem_insert.mpr ((mem_insert.mp w).imp (r.unique _ (ks hl) _ (s a))
      (fun x => mem_singleton.mpr (r.unique _ (ks hl) _ (s b) (mem_singleton.mp x))))
  have many (l) (hl : l ∈ K) : 2 ≤ #(L l) := by
    apply two_options r (ks hl)
    intro w
    obtain ⟨v,hv⟩ := r.live _ (ks hl)
    obtain ⟨y,u,m⟩ := r.single _ (ks hl) w _ hv
    have x := r.foreign _ (ks hl) y m
    have yn : y ∉ E := by
      intro t
      rcases mem_insert.mp t with p|p
      · exact x i (s a) p.symm
      exact x j (s b) (mem_singleton.mp p).symm
    have yh : y ∈ alphabet (words L K) := word_sub (mem_words.mpr ⟨_,hl,hv⟩) u
    have cn := full_letter_count r ks
      (insert_subset_iff.mpr ⟨yh,inside.trans (word_sub hz)⟩)
      (fun l hl o => (mem_insert.mp o).elim (x l (ks hl)) (no l hl))
    rw [card_insert_of_notMem yn,e] at cn
    have cap := alphabet_bound r ks hz run
    omega
  have t := early_count r ks hz run many inside no
  omega

theorem repair (s : I ⊆ S) (h : Critical I L)
    (a : i ∈ I) (b : j ∈ I) (d : i ≠ j) (p : z ∈ L i) (q : z ∈ L j)
    (good : ¬bad i j z) : ∃ f, Meets I L bad f := by
  obtain ⟨g,ok,pair⟩ := sparse_choice (repair_hall r s h a b d p q) bad
  let E : Finset ι := {i,j}
  let f (l : ι) := if l ∈ E then z else g l
  have yes (l) (m : l ∈ E) : f l = z := ite_eq_left m
  have out (l) (m : l ∉ E) : f l = g l := ite_eq_right m
  have outside (l) (x : l ∈ I) (m : l ∉ E) : f l ≠ z := by
    rw [out _ m]
    exact (mem_erase.mp (ok l (mem_sdiff.mpr ⟨x,m⟩))).1
  refine ⟨f,?_,?_⟩
  · intro l x
    by_cases w : l ∈ E
    · rw [yes _ w]
      rcases mem_insert.mp w with rfl|e
      · exact p
      rwa [mem_singleton.mp e]
    rw [out _ w]
    exact (mem_erase.mp (ok l (mem_sdiff.mpr ⟨x,w⟩))).2
  intro l x t y ne eq
  by_cases u : l ∈ E
  · have v : t ∈ E := Classical.byContradiction fun o =>
      outside t y o (eq.symm.trans (yes _ u))
    rw [yes _ u]
    simp only [E,mem_insert,mem_singleton] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · exact False.elim (ne rfl)
    · exact good
    · exact fun g => good (r.symm _ (s b) _ (s a) _ q p g)
    exact False.elim (ne rfl)
  have v : t ∉ E := fun e => outside l x u (eq.trans (yes _ e))
  rw [out _ u,out _ v] at eq
  rw [out _ u]
  exact pair _ (mem_sdiff.mpr ⟨x,u⟩) _ (mem_sdiff.mpr ⟨y,v⟩) ne eq

end PrivateCover.Routing
