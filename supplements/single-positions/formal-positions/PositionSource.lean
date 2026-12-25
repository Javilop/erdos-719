module

public import PositionBoundary

/-! One source of local rows per run suffices. For an ordinary maximum packing even the at-most-one-private-replacement test can be stated without marks. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

def Linked (S P : Parts α) (B : Family α) := ConnectedBy (Link S P S) B

def OneSource (F : Family α) (S P : Parts α) :=
  ∀ B ⊆ both F S P, Linked S P B →
    ∀ i ∈ vertices S B, ∀ j ∈ vertices S B, (lone F S P i).Nonempty →
      (lone F S P j).Nonempty → i = j

theorem Interval.linked (d : Interval F S P B I) : Linked S P B := by
  intro C m h
  obtain ⟨t,a,u,b,i,_,l,r,q⟩ := d.connected C m h
  exact ⟨t,a,u,b,i,(mem_contacts.mp l).1,l,r,q⟩

theorem one_source (o : Product F S P) (p : Paths Reciprocal S) (h : OneSource F S P)
    (n : #S + #P = packingNumber F) : coverNumber F ≤ 3 * packingNumber F := by
  apply no_bad_bound o n
  intro B b
  obtain ⟨I,d,i,j,q,e,a,c⟩ := b.ends o p
  have v := (mem_sdiff.mp (show i ∈ vertices S B \ I by rw [e];simp)).1
  have w := (mem_sdiff.mp (show j ∈ vertices S B \ I by rw [e];simp)).1
  obtain ⟨t,l⟩ := card_pos.mp (vertex_pos v)
  obtain ⟨u,k⟩ := card_pos.mp (vertex_pos w)
  obtain ⟨_,r,_⟩ := a _ l
  obtain ⟨_,s,_⟩ := c _ k
  exact q (h B d.rows d.linked _ v _ w ⟨_,r⟩ ⟨_,s⟩)

def Private (F A : Family α) (u : Row α) :=
  ∃ t ∈ F \ A, Touch t u ∧ ∀ v ∈ A, v ≠ u → Avoid t v

theorem pending_outside (o : Product F S P) (h : Pending F S P t)
    (m : i ∈ S) : t ≠ owner i := by
  rintro rfl
  obtain ⟨x,l⟩ := card_pos.mp (by rw [(o.single _ m).left];decide : 0 < #i.1)
  exact h.2.1 ⟨_,mem_biUnion.mpr ⟨i,m,mem_image_of_mem _ l⟩,
    insert_subset (mem_union_left _ l) subset_union_right⟩

theorem private_of_lone (p : Input F A J) (m : Marks A mark)
    (h : t ∈ lone F (marked A mark) (foldAll J) i) : Private F A (owner i) := by
  obtain ⟨q,d⟩ := mem_lone.mp h
  have l := (mem_contacts.mp (show i ∈ contacts (marked A mark) t by rw [d];simp)).2
  refine ⟨t,mem_sdiff.mpr ⟨q.1,?_⟩,l,?_⟩
  · intro a
    exact pending_outside (p.attach.attach m) q (mem_image_of_mem _ a) (m.owner_eq a).symm
  intro u a b
  apply not_touch.mp
  intro e
  have j := mem_contacts.mpr (show position mark u ∈ marked A mark ∧
      Touch t (owner (position mark u)) from ⟨mem_image_of_mem _ a,by rw [m.owner_eq a];exact e⟩)
  rw [d,mem_singleton] at j
  exact b ((m.owner_eq a).symm.trans (congrArg owner j))

theorem private_bound (p : Input F A J) (n : #A + #J = packingNumber F)
    (d : ∀ B ⊆ A, 2 * #B ≤ #(ground B))
    (h : ∀ t ∈ A, ∀ u ∈ A, Private F A t → Private F A u → t = u) :
    coverNumber F ≤ 3 * packingNumber F := by
  obtain ⟨_,m,a,o⟩ := path_input p d
  refine one_source o a ?_ (by rw [p.count,m.count,n])
  intro B _ _ i b j c v w
  obtain ⟨t,r⟩ := v
  obtain ⟨u,s⟩ := w
  obtain ⟨b₁,b₂⟩ := owner_marked m (vertices_sub _ _ b)
  obtain ⟨c₁,c₂⟩ := owner_marked m (vertices_sub _ _ c)
  have e := h _ b₁ _ c₁ (private_of_lone p m r) (private_of_lone p m s)
  rw [e] at b₂
  exact b₂.symm.trans c₂

end Representatives.Positions
