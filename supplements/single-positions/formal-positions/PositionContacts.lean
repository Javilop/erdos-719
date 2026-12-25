module

public import PositionRows

/-! Each pending row has one or two contacted singles once the exchange test has passed. Two contacts force the entire union of the representatives. -/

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

def contacts (S : Parts α) (t : Row α) := S.filter fun i => Touch t (owner i)

def both (F : Family α) (S P : Parts α) :=
  F.filter fun t => Pending F S P t ∧ #(contacts S t) = 2

def lone (F : Family α) (S P : Parts α) (i : Part α) :=
  F.filter fun t => Pending F S P t ∧ contacts S t = {i}

theorem mem_contacts : i ∈ contacts S t ↔ i ∈ S ∧ Touch t (owner i) := mem_filter

theorem mem_both : t ∈ both F S P ↔ Pending F S P t ∧ #(contacts S t) = 2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1.1,h⟩⟩

theorem mem_lone : t ∈ lone F S P i ↔ Pending F S P t ∧ contacts S t = {i} :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1.1,h⟩⟩

theorem Pending.contact (p : Pending F S P t) (s : Stable F S P) :
    (contacts S t).Nonempty := by
  obtain ⟨i,m,l⟩ := s.owned p.1 p.2.2
  exact ⟨_,mem_contacts.mpr ⟨m,l⟩⟩

theorem Pending.rep (p : Pending F S P t) (o : Product F S P) (h : i ∈ contacts S t) :
    i.1 ⊆ t :=
  (near_of_miss o (mem_contacts.mp h).1 (mem_contacts.mp h).2 p.2.1).rep

theorem Pending.exactly (p : Pending F S P t) (o : Product F S P)
    (a : i ∈ contacts S t) (b : j ∈ contacts S t) (n : i ≠ j) :
    contacts S t = {i,j} ∧ Reciprocal i j ∧ t = i.1 ∪ j.1 := by
  obtain ⟨m,q⟩ := mem_contacts.mp a
  obtain ⟨l,r⟩ := mem_contacts.mp b
  have v := double_contact o m l n p.1 (near_of_miss o m q p.2.1) (near_of_miss o l r p.2.1)
  refine ⟨Subset.antisymm ?_ (insert_subset a (singleton_subset_iff.mpr b)),v⟩
  intro k d
  have e := (mem_contacts.mp d).1
  obtain ⟨z,h⟩ := card_pos.mp (by rw [(o.single _ e).left];decide : 0 < #k.1)
  have f := p.rep o d h
  rw [v.2,mem_union] at f
  rw [mem_insert,mem_singleton]
  exact f.imp (o.rep_unique e m h) (o.rep_unique e l h)

theorem Pending.limit (p : Pending F S P t) (o : Product F S P) : #(contacts S t) ≤ 2 := by
  by_cases q : #(contacts S t) ≤ 1
  · omega
  obtain ⟨i,a⟩ := card_pos.mp (by omega : 0 < #(contacts S t))
  obtain ⟨j,b,n⟩ := exists_mem_ne (by omega : 1 < #(contacts S t)) i
  rw [(p.exactly o a b n.symm).1]
  exact card_le_two

theorem Pending.either (p : Pending F S P t) (o : Product F S P) (s : Stable F S P) :
    t ∈ both F S P ∨ ∃ i ∈ S, t ∈ lone F S P i := by
  have u := p.limit o
  have l := card_pos.mpr (p.contact s)
  by_cases e : #(contacts S t) = 2
  · exact .inl (mem_both.mpr ⟨p,e⟩)
  obtain ⟨i,m⟩ := card_eq_one.mp (show #(contacts S t) = 1 by omega)
  have f := (mem_contacts.mp (show i ∈ contacts S t by rw [m];simp)).1
  exact .inr ⟨i,f,mem_lone.mpr ⟨p,m⟩⟩

theorem lone_local (h : t ∈ lone F S P i) : Local F S P i t := by
  obtain ⟨p,m⟩ := mem_lone.mp h
  refine ⟨p.1,?_,p.2.2⟩
  intro j u n
  apply not_touch.mp
  intro d
  have a := mem_contacts.mpr ⟨u,d⟩
  rw [m,mem_singleton] at a
  exact n a

theorem lone_compatible (o : Product F S P) (s : Stable F S P)
    (a : t ∈ lone F S P i) (b : u ∈ lone F S P i) : Compatible P t u := by
  by_cases h : Touch t u
  · exact .inl h
  have m := (mem_contacts.mp (show i ∈ contacts S t by rw [(mem_lone.mp a).2];simp)).1
  obtain ⟨g,l,x,y,c⟩ := s.clash o m (lone_local a) (lone_local b) (not_touch.mp h)
  exact .inr ⟨_,l,x,by rw [c.ends];simp,y,by rw [c.ends];simp,c.ne,c.first,c.second⟩

end Representatives.Positions
