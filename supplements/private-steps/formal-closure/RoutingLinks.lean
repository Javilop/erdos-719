module

public import RoutingHall

/-! A deficient set is connected through shared list entries. The same growth argument applies after reserving one prescribed word. -/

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

def Runs (I : Finset ι) (L : ι → Finset (Finset σ)) (z : Finset σ) :=
  ∀ B ⊆ words L I, z ∈ B → B ≠ words L I →
    ∃ i ∈ I, ∃ u ∈ L i, ∃ v ∈ L i, u ∈ B ∧ v ∉ B

omit [DecidableEq ι] in
theorem crossing (s : B ⊆ words L I) (ne : B ≠ words L I)
    (bound : near I L B ≠ I → words L (near I L B) ⊆ B → False) :
    ∃ i ∈ I, ∃ u ∈ L i, ∃ v ∈ L i, u ∈ B ∧ v ∉ B := by
  by_contra! no
  have sub : words L (near I L B) ⊆ B := by
    intro w hw
    obtain ⟨i,hi,x⟩ := mem_words.mp hw
    obtain ⟨hi,v,t,p⟩ := mem_near.mp hi
    exact no i hi v t w x p
  apply bound _ sub
  intro e
  rw [e] at sub
  exact ne (Subset.antisymm s sub)

theorem Critical.linked (h : Critical I L) : Linked I L := by
  intro B s b ne
  exact crossing s ne fun t v =>
    (h.near_count s b).not_ge ((h.proper _ near_sub t).trans (card_le_card v))

def cut (L : ι → Finset (Finset σ)) (z : Finset σ) (i : ι) := (L i).erase z

omit [DecidableEq ι] in
theorem words_cut (L : ι → Finset (Finset σ)) (z : Finset σ) (I : Finset ι) :
    words (cut L z) I = (words L I).erase z := by
  ext w
  simp only [mem_words,cut,mem_erase]
  exact ⟨fun ⟨i,hi,a,t⟩ => ⟨a,i,hi,t⟩,fun ⟨a,i,hi,t⟩ => ⟨i,hi,a,t⟩⟩

omit [DecidableEq ι] in
theorem cut_size (h : Critical I (cut L z)) (b : #I ≤ #(words L I)) :
    z ∈ words L I ∧ #(words L I) = #I := by
  have f := h.small
  rw [words_cut] at f
  have a : z ∈ words L I := by
    by_contra e
    rw [erase_eq_of_notMem e] at f
    omega
  have c := card_erase_add_one a
  exact ⟨a,by omega⟩

theorem cut_runs (h : Critical I (cut L z)) (b : #I ≤ #(words L I)) :
    Runs I L z := by
  intro B s v ne
  apply crossing s ne
  intro p t
  have a := h.proper _ (near_sub (L := L) (B := B)) p
  rw [words_cut] at a
  have g : (words L (near I L B)).erase z ⊆ B.erase z := by
    intro u hu
    obtain ⟨q,e⟩ := mem_erase.mp hu
    exact mem_erase.mpr ⟨q,t e⟩
  have f := a.trans (card_le_card g)
  have w := card_le_card (far_sub (I := I) (L := L) (B := B))
  have missing : I \ near I L B ≠ I := by
    intro e
    obtain ⟨i,hi,t⟩ := mem_words.mp (s v)
    exact (mem_sdiff.mp (show i ∈ I \ near I L B by rwa [e])).2 (mem_near.mpr ⟨hi,z,t,v⟩)
  have f' := h.proper _ sdiff_subset missing
  rw [words_cut] at f'
  have w' := f'.trans ((card_le_card (erase_subset _ _)).trans w)
  have q := card_sdiff_add_card_eq_card s
  have y := card_sdiff_add_card_eq_card (near_sub (I := I) (L := L) (B := B))
  have k := card_erase_add_one v
  have x := (cut_size h b).2
  omega

end PrivateCover.Routing
