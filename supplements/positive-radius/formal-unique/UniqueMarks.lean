module

public import UniqueBlock
import all PrivateDirections

/-! Potential requests use an ordered pair of disjoint two-sets. The first is common to the marked faces and the second consists of the omitted points. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

variable {B' : Finset (Piece α)} {s₁ s₂ s₃ : Roster α} {e₁ e₂ e₃ : Entry α}

variable {Y : Scene 4 F M} {S : Piece α → Roster α}


def label (Y : Scene 4 F M) (I : Piece α) (t : Row α) : Entry α :=
  (t \ marks Y I t,marks Y I t)

def Real (Y : Scene 4 F M) (I : Piece α) (e : Entry α) :=
  ∃ t ∈ F, #(marks Y I t) = 2 ∧ label Y I t = e

structure Twin (e : Entry α) : Prop where
  left : #e.1 = 2
  right : #e.2 = 2
  sep : Disjoint e.1 e.2

theorem label_row (Y : Scene 4 F M) (I : Piece α) (t : Row α) :
    (label Y I t).1 ∪ (label Y I t).2 = t :=
  sdiff_union_of_subset (marks_sub _ _ _)

theorem Real.twin (g : Real Y I e₁) : Twin e₁ := by
  obtain ⟨t,a,b,rfl⟩ := g
  refine ⟨?_,b,disjoint_left.mpr fun _ e => (mem_sdiff.mp e).2⟩
  have h := card_sdiff_add_card_eq_card (marks_sub Y I t)
  rw [b,Y.frame.size _ a] at h
  change #(t \ marks Y I t) = 2
  omega

omit [DecidableEq α] in
theorem Twin.swap (x : Twin e₁) : Twin e₁.swap := ⟨x.right,x.left,x.sep.symm⟩

theorem Real.marked (g : Real Y I e₁) (a' : a ∈ e₁.2) :
    ∃ s, Available Y I s ∧ ∃ p, Uses s p ∧ insert a e₁.1 ⊆ p := by
  obtain ⟨t,i,h,rfl⟩ := g
  change a ∈ marks Y I t at a'
  obtain ⟨b,k⟩ := card_pos.mp (show 0 < #((marks Y I t).erase a) from by
    have := card_erase_add_one a'
    omega)
  obtain ⟨n,j⟩ := mem_erase.mp k
  obtain ⟨_,s,x,p,y,z⟩ := mem_marks.mp j
  refine ⟨s,x,p,y,Subset.trans (insert_subset ?_ ?_) z⟩
  · exact mem_erase.mpr ⟨n.symm,(mem_marks.mp a').1⟩
  intro l f
  obtain ⟨m,r⟩ := mem_sdiff.mp f
  exact mem_erase.mpr ⟨fun e => r (e.symm ▸ j),m⟩

theorem Real.unique [Nonempty α] (d : Division Y M B') (o : Best Y)
    (i : I ∈ B') (j : J ∈ B') (r : Real Y I e₁) (s : Real Y J e₂)
    (eq : e₁.1 = e₂.1) (a₁ : a ∈ e₁.2) (a₂ : a ∈ e₂.2) : I = J := by
  by_contra ng
  obtain ⟨_,x,_,p,h⟩ := r.marked a₁
  obtain ⟨_,y,_,q,l⟩ := s.marked a₂
  rw [←eq] at l
  have m := card_le_card (subset_inter h l)
  rw [card_insert_of_notMem (fun g => disjoint_left.mp r.twin.sep g a₁),r.twin.left] at m
  have f := pairwise_choices d o i j ng x y p q
  unfold Avoid at f
  omega

theorem flip_label [Nonempty α] (d : Division Y M B') (o : Best Y)
    (i : I ∈ B') (j : J ∈ B') (n : I ≠ J) (size : #t = 4)
    (a : 2 ≤ #(marks Y I t)) (b : 2 ≤ #(marks Y J t)) :
    #(marks Y I t) = 2 ∧ #(marks Y J t) = 2 ∧ (label Y I t).swap = label Y J t := by
  have h := marks_disjoint d o i j n size
  have s := union_subset (marks_sub Y I t) (marks_sub Y J t)
  have e := card_le_card s
  rw [card_union_of_disjoint h,size] at e
  have f := eq_of_subset_of_card_le s (by rw [card_union_of_disjoint h,size];omega)
  refine ⟨by omega,by omega,Prod.ext ?_ ?_⟩
  · change marks Y I t = t \ marks Y J t
    ext x
    have q : x ∈ marks Y I t ∨ x ∈ marks Y J t ↔ x ∈ t :=
      (mem_union.symm.trans (by rw [f]))
    rw [mem_sdiff]
    exact ⟨fun g => ⟨q.mp (.inl g),disjoint_left.mp h g⟩,fun g =>
      (q.mpr g.1).resolve_right g.2⟩
  change t \ marks Y I t = marks Y J t
  ext x
  have q : x ∈ marks Y I t ∨ x ∈ marks Y J t ↔ x ∈ t :=
    (mem_union.symm.trans (by rw [f]))
  rw [mem_sdiff]
  exact ⟨fun g => (q.mpr g.1).resolve_left g.2,fun g =>
    ⟨q.mp (.inr g),disjoint_left.mp h.symm g⟩⟩

end PrivateCover.Full.Unique
