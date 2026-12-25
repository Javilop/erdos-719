module

public import UniqueExamples
import all PrivateDirections

/-! Tagging a finite family by distinct first coordinates. We count arbitrary subfamilies by slices, without assumptions on the cardinality of the ambient types. -/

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


def tagged (i : β) (u : Finset α) := u.image (Prod.mk i)

def copies (I : Finset β) (F : Finset (Finset α)) := I.biUnion fun i => F.image (tagged i)

def slice (F : Finset (Finset α)) (N : Finset (Finset (β × α))) (i : β) :=
  F.filter fun t => tagged i t ∈ N

theorem mem_tag : (j,x) ∈ tagged i u ↔ j = i ∧ x ∈ u := by
  simp [tagged,eq_comm,and_comm]

theorem tag_fst {a : β × α} (e : a ∈ tagged i u) : a.1 = i :=
  (mem_tag.mp e).1

theorem tag_snd {a : β × α} (e : a ∈ tagged i u) : a.2 ∈ u :=
  (mem_tag.mp e).2

theorem tag_inj (i : β) : Function.Injective (tagged i : Finset α → Finset (β × α)) := by
  intro u v e
  ext x
  have h : (i,x) ∈ tagged i u ↔ (i,x) ∈ tagged i v := by rw [e]
  simpa only [mem_tag,true_and] using h

theorem tag_card (i : β) (u : Finset α) : #(tagged i u) = #u :=
  card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2

theorem tag_index (h : u.Nonempty) (e : tagged i u ⊆ tagged j v) : i = j := by
  obtain ⟨x,a⟩ := h
  exact tag_fst (e (mem_tag.mpr ⟨rfl,a⟩))

theorem tag_subset : tagged i u ⊆ tagged i v ↔ u ⊆ v :=
  image_subset_image_iff (fun _ _ h => (Prod.mk.inj h).2)

theorem tag_inter (i : β) (u v : Finset α) :
    #(tagged i u ∩ tagged i v) = #(u ∩ v) := by
  have e : tagged i u ∩ tagged i v = tagged i (u ∩ v) := by
    ext ⟨j,x⟩
    simp only [mem_tag,mem_inter]
    grind only
  rw [e,tag_card]

theorem tag_apart (h : i ≠ j) (u v : Finset α) :
    #(tagged i u ∩ tagged j v) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro a e
  obtain ⟨p,q⟩ := mem_inter.mp e
  exact h ((tag_fst p).symm.trans (tag_fst q))

theorem mem_copies :
    r ∈ copies I F ↔ ∃ i ∈ I, ∃ t ∈ F, tagged i t = r := by
  simp only [copies,mem_biUnion,mem_image]

theorem in_copies (a : i ∈ I) (b : t ∈ F) : tagged i t ∈ copies I F :=
  mem_copies.mpr ⟨i,a,t,b,rfl⟩

theorem of_copies (g : ∀ t ∈ F, t.Nonempty) (p : tagged i t ∈ copies I F) : t ∈ F := by
  obtain ⟨j,_,z,l,r⟩ := mem_copies.mp p
  have e := tag_index (g _ l) r.subset
  subst j
  exact tag_inj i r ▸ l

theorem mem_slice : t ∈ slice F N i ↔ t ∈ F ∧ tagged i t ∈ N := mem_filter

theorem slice_sub (F : Finset (Finset α)) (N : Finset (Finset (β × α))) (i : β) :
    slice F N i ⊆ F := filter_subset _ _

theorem slice_count (g : ∀ t ∈ F, t.Nonempty) (h : N ⊆ copies I F) :
    ∑ i ∈ I, #(slice F N i) = #N := by
  let S := fun i => (slice F N i).image (tagged i)
  have f : I.biUnion S = N := by
    ext z
    constructor
    · intro e
      obtain ⟨i,_,x⟩ := mem_biUnion.mp e
      obtain ⟨t,a,rfl⟩ := mem_image.mp x
      exact (mem_slice.mp a).2
    intro e
    obtain ⟨i,a,t,b,rfl⟩ := mem_copies.mp (h e)
    exact mem_biUnion.mpr ⟨i,a,mem_image_of_mem _ (mem_slice.mpr ⟨b,e⟩)⟩
  have d : (I : Set β).PairwiseDisjoint S := by
    intro i _ j _ q
    apply disjoint_left.mpr
    intro r a b
    obtain ⟨u,x,rfl⟩ := mem_image.mp a
    obtain ⟨v,y,e⟩ := mem_image.mp b
    exact q (tag_index (g _ (mem_slice.mp x).1) e.symm.subset)
  have w := card_biUnion d
  rw [f] at w
  rw [w]
  exact sum_congr rfl fun i _ => (card_image_of_injective _ (tag_inj i)).symm

theorem copies_count (I : Finset β) (g : ∀ t ∈ F, t.Nonempty) :
    #(copies I F) = #I * #F := by
  rw [←slice_count g (Subset.refl (copies I F))]
  have e (i : β) (a : i ∈ I) : slice F (copies I F) i = F :=
    Subset.antisymm (slice_sub _ _ _) (fun _ b => mem_slice.mpr ⟨b,in_copies a b⟩)
  rw [sum_congr rfl (fun i a => congrArg Finset.card (e i a))]
  simp

end PrivateCover.Equality
