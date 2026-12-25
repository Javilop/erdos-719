module

public import Selection
import all PrivateDirections

/-! Faces bought at one representative. Two spare deletions can be merged into one face on an enlarged support. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

def buys (u H : Row α) := H.image (fun a => u.erase a)

theorem buy_sub (g : H ⊆ u) (su : #u = k) : Faces k (buys u H) := by
  intro x hx
  obtain ⟨_,a,rfl⟩ := mem_image.mp hx
  rw [card_erase_add_one (g a),su]

theorem buy_present (a : d ∈ H) : u.erase d ∈ buys u H :=
  mem_image_of_mem _ a

theorem Move.face (x : Move u t d e) : u.erase d ⊆ t :=
  fun _ h => x.keep (mem_erase.mp h).2 (mem_erase.mp h).1

theorem Move.hit (x : Move u t d e) (l : u.erase d ∈ A) : Hits A t := ⟨_,l,x.face⟩

theorem buy_rep (x : H.Nonempty) : Hits (buys u H) u := by
  obtain ⟨a,y⟩ := x
  exact ⟨_,buy_present y,erase_subset a u⟩

omit [DecidableEq α] in
theorem hit_mono (h : Hits A t) (b : A ⊆ B) : Hits B t := by
  obtain ⟨g,f,e⟩ := h
  exact ⟨g,b f,e⟩

omit [DecidableEq α] in
theorem faces_mono (h : Faces k A) (b : B ⊆ A) : Faces k B :=
  fun _ f => h _ (b f)

theorem faces_union (a : Faces k A) (b : Faces k B) : Faces k (A ∪ B) :=
  fun _ f => (mem_union.mp f).elim (a _) (b _)

theorem faces_bundle {β : Type*} {W : Finset β} {cost : β → Finset (Row α)}
    (g : ∀ i ∈ W, Faces k (cost i)) : Faces k (W.biUnion cost) := by
  intro u hu
  obtain ⟨_,f,e⟩ := mem_biUnion.mp hu
  exact g _ f u e

theorem full_cost (s : #u = k) : Faces k (allFaces u) ∧ #(allFaces u) ≤ k :=
  ⟨buy_sub (Subset.refl _) s,card_image_le.trans s.le⟩

theorem Frame.full (h : Frame k F M) (a : u ∈ M) (b : Touch k u t) :
    Hits (allFaces u) t := allHit h.rank (h.rep_size a) b

structure Cheap (k : ℕ) (u p c : Row α) (A : Finset (Row α)) : Prop where
  good : Faces k A
  bound : #A ≤ k - 1
  rep : Hits A u
  miss : ∀ t, Touch k u t → ¬Hits A t → Avoid k p t ∧ ¬ u \ t ⊆ c

theorem Frame.pay (h : Frame k F M) (a : u ∈ M) (x : Private k F M u p)
    (b : #s ≤ k - 3) : ∃ A, Cheap k u p s A := by
  have su := h.rep_size a
  have sp := h.private_size x
  have hd := card_sdiff_add_card_inter (u ∩ p) s
  have hd' := card_le_card (inter_subset_right : (u ∩ p) ∩ s ⊆ s)
  have f := x.2.2.1
  unfold Touch at f
  have g := h.rank
  obtain ⟨j,hj,sj⟩ := exists_subset_card_eq (by omega : 2 ≤ #((u ∩ p) \ s))
  have cost := ordinaryCost g su sp x.2.2.1 (private_ne a x) hj sj
  refine ⟨_,cost.1,cost.2,?_,fun _ d e => unpaid g su sp hj sj d e⟩
  by_contra ng
  exact disjoint_tests (rev x.2.2.1) (unpaid g su sp hj sj (touch_self su) ng).1

theorem bundle_bound {β : Type*} [DecidableEq β] {W : Finset β} {cost : β → Finset (Row α)}
    {n : ℕ} (g : ∀ i ∈ W, #(cost i) ≤ n) : #(W.biUnion cost) ≤ #W * n :=
  unionBound W cost n g

theorem bundle_sub {β : Type*} {W : Finset β} {cost : β → Finset (Row α)} {i : β}
    (hi : i ∈ W) : cost i ⊆ W.biUnion cost :=
  fun _ e => mem_biUnion.mpr ⟨i,hi,e⟩

end PrivateCover.Full
