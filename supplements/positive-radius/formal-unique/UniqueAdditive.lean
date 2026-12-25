module

public import UniqueDisjoint
import all PrivateDirections

/-! Triple covers restrict to each slice, and a tetrahedron in a disjoint union cannot mix coordinates. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Equality
open Finset Submission
open scoped Classical
set_option autoImplicit false

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {F A B M H : Finset (Finset α)} {s t u v w p q : Finset α}
  {C N : Finset (Finset (β × α))} {r z : Finset (β × α)}
  {I : Finset β} {i j : β} {x : α} {l m n : ℕ}


theorem shadow_live (u : Finset α) (h : u ∈ shadow F) : u.Nonempty :=
  card_pos.mp (by rw [(mem_shadow.mp h).1];decide)

theorem slice_cover (a : i ∈ I) (h : coversByTriples (copies I F) C) :
    coversByTriples F (slice (shadow F) C i) := by
  refine ⟨fun _ j => (mem_shadow.mp (mem_slice.mp j).1).1,?_⟩
  intro t j
  obtain ⟨r,l,p⟩ := h.2 _ (in_copies a j)
  have e := inside_tag p
  let z := r.image Prod.snd
  have d : #z = 3 := by rw [←tag_card i,show tagged i z = r from e,h.1 _ l]
  have s : z ⊆ t := (tag_subset (i := i)).mp (by rw [show tagged i z = r from e];exact p)
  exact ⟨z,mem_slice.mpr ⟨mem_shadow.mpr ⟨d,t,j,s⟩,by rw [show tagged i z = r from e];exact l⟩,s⟩

theorem copies_lower (h : ∀ A, coversByTriples F A → n ≤ #A)
    (g : coversByTriples (copies I F) C) : #I * n ≤ #C := by
  let B := C ∩ shadow (copies I F)
  have d : B ⊆ copies I (shadow F) := by
    rw [←copies_shadow]
    exact inter_subset_right
  have f := sum_le_sum (s := I) (fun i a => h _ (slice_cover a (shadow_restrict g)))
  have l : ∑ _i ∈ I, n = #I * n := by simp
  rw [l] at f
  change #I * n ≤ ∑ i ∈ I, #(slice (shadow F) B i) at f
  rw [slice_count shadow_live d] at f
  exact f.trans (card_le_card inter_subset_left)

theorem tetra_constant [Fintype α] (h : r ∈ tetrahedra (I ×ˢ univ) (copies I H))
    {a b : β × α} (e : a ∈ r) (f : b ∈ r) : a.1 = b.1 := by
  by_cases n : a = b
  · rw [n]
  obtain ⟨_,l,t⟩ := mem_tetrahedra.mp h
  have s : ¬r ⊆ {a,b} := fun p => by
    have d := card_le_card p
    rw [l,Full.pair_size n] at d
    omega
  obtain ⟨c,i,j⟩ := not_subset.mp s
  simp only [mem_insert,mem_singleton,not_or] at j
  have d := t {a,b,c} (insert_subset e (insert_subset f (singleton_subset_iff.mpr i)))
    (Full.three_size n (Ne.symm j.1) (Ne.symm j.2))
  obtain ⟨k,_,v,_,x⟩ := mem_copies.mp d
  have p := tag_fst (show a ∈ tagged k v by rw [x];simp)
  exact p.trans (tag_fst (show b ∈ tagged k v by rw [x];simp)).symm

theorem copies_induced [Fintype α] (I : Finset β) (g : ∀ t ∈ F, #t = 4)
    (h : tetrahedra univ (shadow F) = F) :
    tetrahedra (I ×ˢ univ) (shadow (copies I F)) = copies I F := by
  ext r
  rw [copies_shadow]
  constructor
  · intro l
    obtain ⟨a,b,c⟩ := mem_tetrahedra.mp l
    obtain ⟨x,e⟩ := card_pos.mp (by rw [b];decide : 0 < #r)
    have i := (mem_product.mp (a e)).1
    have y : r ⊆ tagged x.1 univ :=
      fun z f => mem_tag.mpr ⟨tetra_constant l f e,mem_univ _⟩
    have k := inside_tag y
    refine mem_copies.mpr ⟨x.1,i,r.image Prod.snd,?_,k⟩
    rw [←h,mem_tetrahedra]
    refine ⟨subset_univ _,by rw [←tag_card x.1,k,b],?_⟩
    intro u m q
    apply of_copies (i := x.1) (I := I) shadow_live
    apply c
    · exact (tag_subset.mpr m).trans k.subset
    rw [tag_card,q]
  intro j
  obtain ⟨i,a,t,b,rfl⟩ := mem_copies.mp j
  apply mem_tetrahedra.mpr
  refine ⟨fun z m => mem_product.mpr ⟨(tag_fst m).symm ▸ a,mem_univ _⟩,
    (tag_card _ _).trans (g _ b),?_⟩
  intro u d e
  rw [←copies_shadow]
  exact mem_shadow.mpr ⟨e,_,in_copies a b,d⟩

end PrivateCover.Equality
