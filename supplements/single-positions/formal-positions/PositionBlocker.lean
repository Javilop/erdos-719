module

public import PositionCollisions

/-! No two interval rows can have a witness. Any remaining witness across the proposed insertion must involve an end row. -/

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

theorem Compatible.meet (o : Product F S P) (h : Compatible P t u) : (t ∩ u).Nonempty := by
  rcases h with d | ⟨g,m,x,a,y,b,_,v,w⟩
  · exact card_pos.mp ((show 0 < 3 by decide).trans_le d)
  by_contra ng
  have p := o.pair _ m
  have q : t ∩ side g x ∪ (u ∩ side g y) ⊆ g.1 ∪ g.2 := by
    refine union_subset (inter_subset_right.trans ?_) (inter_subset_right.trans ?_)
    · exact insert_subset (mem_union_right _ a) subset_union_left
    exact insert_subset (mem_union_right _ b) subset_union_left
  have r : Disjoint (t ∩ side g x) (u ∩ side g y) := disjoint_left.mpr
    (fun z i j => ng ⟨z,mem_inter.mpr ⟨(mem_inter.mp i).1,(mem_inter.mp j).1⟩⟩)
  have f := card_le_card q
  rw [card_union_of_disjoint r,card_union_of_disjoint p.apart,p.core,p.ends] at f
  unfold Touch at v w
  omega

theorem doubles_meet (o : Product F S P) (m : t ∈ both F S P)
    (l : u ∈ both F S P) (h : Compatible P t u) :
    ∃ i ∈ contacts S t, i ∈ contacts S u := by
  obtain ⟨x,a⟩ := h.meet o
  obtain ⟨b,c⟩ := mem_inter.mp a
  obtain ⟨p,d⟩ := mem_both.mp m
  obtain ⟨i,j,n,e⟩ := card_eq_two.mp d
  have r : i ∈ contacts S t := by rw [e];simp
  have q : j ∈ contacts S t := by rw [e];simp
  rw [(p.exactly o r q n).2.2,mem_union] at b
  rcases b with k | k
  · exact ⟨i,r,mark_contact o l (mem_contacts.mp r).1 ⟨x,mem_inter.mpr ⟨k,c⟩⟩⟩
  exact ⟨j,q,mark_contact o l (mem_contacts.mp q).1 ⟨x,mem_inter.mpr ⟨k,c⟩⟩⟩

theorem Interval.independent (o : Product F S P) (p : Paths Reciprocal S)
    (h : Interval F S P B I) : Independent F S P B := by
  refine ⟨fun _ a => (mem_both.mp (h.rows a)).1,?_⟩
  intro t m u l n d
  obtain ⟨i,a,b⟩ := doubles_meet o (h.rows m) (h.rows l) d
  exact h.shared o p m l n a b d

def Blocker (F : Family α) (S P : Parts α) (B : Family α) (i : Part α) (t : Row α) :=
  t ∈ lone F S P i ∧ ∀ u ∈ incident S B i, ¬Compatible P u t

theorem Interval.blocker (d : Interval F S P B I) (o : Product F S P)
    (p : Paths Reciprocal S) (m : i ∈ vertices S B \ I)
    (b : ∀ t ∈ incident S B i, BlockEnd F S P t i) :
    ∃ t, Blocker F S P B i t := by
  obtain ⟨u,h⟩ := card_eq_one.mp (d.outer_unique o p m)
  obtain ⟨t,a,k⟩ := b u (by rw [h];simp)
  exact ⟨t,a,fun v l => (show v = u by rw [h,mem_singleton] at l;exact l).symm ▸ k⟩

theorem Independent.add (h : Independent F S P B) (a : Pending F S P t)
    (b : ∀ u ∈ B, ¬Compatible P t u) : Independent F S P (insert t B) := by
  constructor
  · intro u l
    rcases mem_insert.mp l with rfl | l
    · exact a
    exact h.1 _ l
  intro u l v m n
  rcases mem_insert.mp l with rfl | x <;> rcases mem_insert.mp m with rfl | y
  · exact False.elim (n rfl)
  · exact b _ y
  · exact fun q => b _ x q.symm
  exact h.2 _ x _ y n

end Representatives.Positions
