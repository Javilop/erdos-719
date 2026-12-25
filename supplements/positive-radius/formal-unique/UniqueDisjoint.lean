module

public import UniqueSlicing
import all PrivateDirections

/-! All private replacements stay in the same copy. Every maximum packing of the union therefore satisfies the original uniqueness test. -/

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


theorem replace_copy (a : i ∈ I) (s : N ⊆ copies I F)
    (h : replacement 4 F (slice F N i) u p) :
    replacement 4 (copies I F) N (tagged i u) (tagged i p) := by
  obtain ⟨j,l,n,b⟩ := h
  refine ⟨in_copies a j,fun q => l (mem_slice.mpr ⟨j,q⟩),by rw [tag_inter];exact n,?_⟩
  intro t d e
  obtain ⟨k,_,v,f,rfl⟩ := mem_copies.mp (s d)
  by_cases r : i = k
  · subst k
    rw [tag_inter]
    exact b v (mem_slice.mpr ⟨f,d⟩) (fun w => e (congrArg (tagged i) w))
  rw [tag_apart r]
  decide

theorem replace_slice (h : replacement 4 (copies I F) N (tagged i u) r) :
    ∃ p, replacement 4 F (slice F N i) u p ∧ tagged i p = r := by
  obtain ⟨j,l,n,b⟩ := h
  obtain ⟨k,_,p,f,rfl⟩ := mem_copies.mp j
  have e : i = k := by
    by_contra ng
    rw [tag_apart ng] at n
    omega
  subst k
  rw [tag_inter] at n
  refine ⟨p,⟨f,fun q => l (mem_slice.mp q).2,n,?_⟩,rfl⟩
  intro v d z
  have g := b _ (mem_slice.mp d).2 (fun r => z (tag_inj i r))
  rw [tag_inter] at g
  exact g

theorem copies_exact (I : Finset β) (g : exactFamily F) : exactFamily (copies I F) := by
  constructor
  · intro t j
    obtain ⟨i,_,u,a,rfl⟩ := mem_copies.mp j
    rw [tag_card,g.1 _ a]
  intro N s p m u b
  have o : Optimum (copies I F) N := ⟨s,p,m⟩
  obtain ⟨i,a,x,d,rfl⟩ := mem_copies.mp (s b)
  have f := o.slice_max g.1 a
  obtain ⟨v,h,j⟩ := g.2 _ f.sub f.pk f.maximum _ (mem_slice.mpr ⟨d,b⟩)
  refine ⟨tagged i v,replace_copy a s h,?_⟩
  intro r k
  obtain ⟨w,z,rfl⟩ := replace_slice k
  exact congrArg (tagged i) (j w z)

theorem inside_tag (h : z ⊆ tagged i t) : tagged i (z.image Prod.snd) = z := by
  ext ⟨j,x⟩
  constructor
  · intro b
    obtain ⟨rfl,b'⟩ := mem_tag.mp b
    obtain ⟨⟨k,y⟩,l,e⟩ := mem_image.mp b'
    change y = x at e
    subst y
    have d : k = j := tag_fst (h l)
    exact d ▸ l
  intro b
  exact mem_tag.mpr ⟨tag_fst (h b),mem_image_of_mem Prod.snd b⟩

theorem copies_shadow (I : Finset β) (F : Finset (Finset α)) :
    shadow (copies I F) = copies I (shadow F) := by
  ext z
  rw [mem_shadow]
  constructor
  · rintro ⟨b,t,j,k⟩
    obtain ⟨i,a,u,d,rfl⟩ := mem_copies.mp j
    have e := inside_tag k
    refine mem_copies.mpr ⟨i,a,z.image Prod.snd,mem_shadow.mpr ⟨?_,u,d,(tag_subset (i := i)).mp ?_⟩,e⟩
    · rw [←tag_card i,e,b]
    rw [e]
    exact k
  intro l
  obtain ⟨i,a,t,b,rfl⟩ := mem_copies.mp l
  obtain ⟨d,u,j,k⟩ := mem_shadow.mp b
  exact ⟨(tag_card i t).trans d,_,in_copies a j,tag_subset.mpr k⟩

end PrivateCover.Equality
