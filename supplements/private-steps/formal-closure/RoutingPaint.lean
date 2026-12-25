module

public import RoutingRepair

/-! In a deficient group with no compatible pair, the slot of an untagged symbol is the same at every occurrence. -/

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

def Rigid (I : Finset ι) (L : ι → Finset (Finset σ)) (bad : ι → ι → Finset σ → Prop) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ z ∈ L i, z ∈ L j → bad i j z

variable (r : Rules S L tag bad paint mark) (s : I ⊆ S) (h : Critical I L)
include r s h

theorem reappears (a : B ⊆ words L I) (b : #(alphabet B) ≤ #B+2)
    (hi : i ∈ I) (u : z ∈ L i) (v : w ∈ L i) (inB : z ∈ B) (out : w ∉ B)
    (base : y ∈ alphabet B) (p : y ∈ w) (no : ∀ i ∈ I, tag i ≠ y) : y ∈ z := by
  by_contra ng
  have bi : insert y (z ∩ w) ⊆ w :=
    insert_subset_iff.mpr ⟨p,inter_subset_right⟩
  have eq := eq_of_subset_of_card_le bi (by
    rw [card_insert_of_notMem (fun t => ng (mem_inter.mp t).1)]
    have q := r.size _ (s hi) _ v
    have d := r.share _ (s hi) _ u _ v
    omega)
  have incl : w ⊆ alphabet B := by
    rw [← eq]
    exact insert_subset_iff.mpr ⟨base,inter_subset_left.trans (word_sub inB)⟩
  have small : alphabet (insert w B) ⊆ alphabet B := by
    intro x hx
    obtain ⟨l,hl,t⟩ := mem_alpha.mp hx
    rcases mem_insert.mp hl with rfl|e
    · exact incl t
    exact word_sub e t
  have up := insert_subset_iff.mpr ⟨mem_words.mpr ⟨i,hi,v⟩,a⟩
  have w' := near_letters r s h up (word_sub (mem_insert_self _ _) p) no
  rw [card_insert_of_notMem out] at w'
  have e := card_le_card small
  omega

theorem stable_paint (rig : Rigid I L bad) (no : ∀ i ∈ I, tag i ≠ y)
    (a : i ∈ I) (u : z ∈ L i) (base : y ∈ z)
    (b : j ∈ I) (v : w ∈ L j) (p : y ∈ w) :
    paint i z y = paint j w y := by
  have same (i) (hi : i ∈ I) (j) (hj : j ∈ I) (z) (u : z ∈ L i) (v : z ∈ L j)
      (x : y ∈ z) : paint i z y = paint j z y := by
    by_cases ne : i = j
    · rw [ne]
    exact r.contact _ (s hi) _ (s hj) _ u v ne (rig _ hi _ hj ne _ u v) y x (no _ hi) (no _ hj)
  let Q (B : Finset (Finset σ)) := ∀ j ∈ I, ∀ w ∈ L j, w ∈ B → y ∈ w → paint i z y = paint j w y
  have f : Q {z} := by
    intro l hl t ht e _
    rw [mem_singleton.mp e] at ht ⊢
    exact same _ a _ hl _ u ht base
  have za : z ∈ words L I := mem_words.mpr ⟨i,a,u⟩
  suffices q : Q (words L I) from q j b w v (mem_words.mpr ⟨j,b,v⟩) p
  apply (root_full r s za (h.run za) Q f _).2
  intro B sub hz cap ih l hl t x d e ht hd m hm z' hz' q k
  rcases mem_insert.mp q with rfl|old
  · have c := reappears r s h sub cap hl x e ht hd (word_sub hz base) k no
    exact (ih l hl t x ht c).trans ((r.fixed _ (s hl) _ x _ e y c k).trans
      (same _ hl _ hm _ e hz' k))
  exact ih m hm z' hz' old k

theorem rigid_single (rig : Rigid I L bad)
    (a : i ∈ I) (b : j ∈ I) (x : #(L i) = 1) (u : #(L j) = 1) : i = j := by
  obtain ⟨z,hz⟩ := r.live _ (s a)
  obtain ⟨w,hw⟩ := r.live _ (s b)
  obtain ⟨p,hp,f⟩ := r.single _ (s a) x _ hz
  obtain ⟨q,hq,g⟩ := r.single _ (s b) u _ hw
  have na := r.foreign _ (s a) _ f
  have nb := r.foreign _ (s b) _ g
  have ca := word_sub (mem_words.mpr ⟨i,a,hz⟩) hp
  have cb := word_sub (mem_words.mpr ⟨j,b,hw⟩) hq
  have e := single_extra r s h ca cb (fun l hl => na l (s hl)) (fun l hl => nb l (s hl))
  subst q
  exact r.forced _ (s a) _ (s b) x u _ hz _ hw p f g
    (stable_paint r s h rig (fun l hl => na l (s hl)) a hz hp b hw hq)

end PrivateCover.Routing
