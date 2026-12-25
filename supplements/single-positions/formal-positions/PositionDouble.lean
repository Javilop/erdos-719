module

public import PositionContacts

/-! The two-choice rows are precisely the earlier exception set. At a given single there are at most two such rows. -/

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

variable {assign : Row α → Part α}

theorem reciprocal_touch (o : Product F S P) (m : i ∈ S)
    (e : (i.2 ∩ j.1).Nonempty) : Touch (i.1 ∪ j.1) (owner i) := by
  obtain ⟨x,l⟩ := e
  obtain ⟨a,b⟩ := mem_inter.mp l
  have v := o.single _ m
  exact touch_sub (insert_face v.left (disjoint_left.mp v.apart.symm a))
    (insert_subset (mem_union_right _ b) subset_union_left)
    (insert_subset (mem_union_right _ a) subset_union_left)

theorem no_direction_subset (o : Product F S P) (m : i ∈ S) (l : j ∈ S) (n : i ≠ j)
    (d : (j.2 ∩ i.1).Nonempty) : ¬ i.2 ⊆ i.1 ∪ j.1 := by
  intro b
  have v := o.single _ m
  have h : i.2 ⊆ j.1 := fun _ q => (mem_union.mp (b q)).resolve_left (disjoint_left.mp v.apart.symm q)
  obtain ⟨x,u⟩ := d
  obtain ⟨s,t⟩ := mem_inter.mp u
  exact (o.ss _ m _ l n).excludes (touch_sub (insert_face v.right (disjoint_left.mp v.apart t))
    (insert_subset (mem_union_left _ t) subset_union_right)
    (insert_subset (mem_union_right _ s) (h.trans subset_union_left)))

theorem exceptional_pending (o : Product F S P) (m : i ∈ S) (l : j ∈ S)
    (d : Reciprocal i j) : ¬Hits (pre S) (i.1 ∪ j.1) := by
  rintro ⟨_,u,f⟩
  obtain ⟨k,g,a⟩ := mem_biUnion.mp u
  obtain ⟨x,v,rfl⟩ := mem_image.mp a
  have c := f (mem_insert_self _ _)
  have z := (subset_insert _ _).trans f
  rcases mem_union.mp c with w | w
  · obtain rfl := o.rep_unique g m v w
    exact no_direction_subset o g l d.1 d.2.2 z
  obtain rfl := o.rep_unique g l v w
  rw [union_comm] at z
  exact no_direction_subset o g m d.1.symm d.2.1 z

theorem both_iff (o : Product F S P) : t ∈ both F S P ↔ t ∈ F ∧ Exceptional S P t := by
  constructor
  · intro l
    obtain ⟨p,h⟩ := mem_both.mp l
    obtain ⟨i,j,n,e⟩ := card_eq_two.mp h
    have m : i ∈ contacts S t := by rw [e];simp
    have b : j ∈ contacts S t := by rw [e];simp
    exact ⟨p.1,⟨_,(mem_contacts.mp m).1,_,(mem_contacts.mp b).1,(p.exactly o m b n).2⟩,p.2.2⟩
  rintro ⟨a,⟨i,m,j,l,d,rfl⟩,k⟩
  have p := show Pending F S P (i.1 ∪ j.1) from ⟨a,exceptional_pending o m l d,k⟩
  have b := mem_contacts.mpr ⟨m,reciprocal_touch o m d.2.1⟩
  have c : j ∈ contacts S (i.1 ∪ j.1) :=
    mem_contacts.mpr ⟨l,by rw [union_comm];exact reciprocal_touch o l d.2.2⟩
  exact mem_both.mpr ⟨p,by rw [(p.exactly o b c d.1).1,card_pair_eq_two_iff.mpr d.1]⟩

theorem both_other (o : Product F S P) (m : t ∈ both F S P) (a : i ∈ contacts S t) :
    ∃ j ∈ S, j ≠ i ∧ Reciprocal i j ∧ t = i.1 ∪ j.1 := by
  obtain ⟨p,h⟩ := mem_both.mp m
  obtain ⟨j,l,n⟩ := exists_mem_ne (by rw [h];decide : 1 < #(contacts S t)) i
  exact ⟨_,(mem_contacts.mp l).1,n,(p.exactly o a l n.symm).2⟩

theorem both_limit (o : Product F S P) (m : i ∈ S) :
    #((both F S P).filter fun t => i ∈ contacts S t) ≤ 2 := by
  let B := (both F S P).filter fun t => i ∈ contacts S t
  have d : ∀ t : {t // t ∈ B}, ∃ j ∈ S, ∃ x ∈ i.2, x ∈ j.1 ∧ t.val = i.1 ∪ j.1 := by
    intro t
    obtain ⟨a,b⟩ := mem_filter.mp t.property
    obtain ⟨j,l,_,r,h⟩ := both_other o a b
    obtain ⟨x,v⟩ := r.2.1
    exact ⟨_,l,_,(mem_inter.mp v).1,(mem_inter.mp v).2,h⟩
  choose g h x y z using d
  have e : #B.attach ≤ #i.2 := by
    apply card_le_card_of_injOn x (fun t _ => y t)
    intro t _ u _ l
    have w := o.rep_unique (h t) (h u) (z t).1 (l.symm ▸ (z u).1)
    exact Subtype.ext (by rw [(z t).2,(z u).2,w])
  rw [card_attach,(o.single _ m).right] at e
  exact e

end Representatives.Positions
