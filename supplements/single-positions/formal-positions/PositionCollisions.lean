module

public import PositionIndependent

/-! Rows at the two ends of a bad interval cannot interact with any nonincident interval row by a common face. The same separation holds for distinct two-choice rows. -/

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

theorem mark_contact (o : Product F S P) (h : t ∈ both F S P) (m : i ∈ S)
    (a : (i.1 ∩ t).Nonempty) : i ∈ contacts S t := by
  obtain ⟨x,b⟩ := a
  obtain ⟨c,d⟩ := mem_inter.mp b
  obtain ⟨p,v⟩ := mem_both.mp h
  obtain ⟨j,k,n,e⟩ := card_eq_two.mp v
  have l : j ∈ contacts S t := by rw [e];simp
  have r : k ∈ contacts S t := by rw [e];simp
  rw [(p.exactly o l r n).2.2,mem_union] at d
  rw [e,mem_insert,mem_singleton]
  exact d.imp (o.rep_unique m (mem_contacts.mp l).1 c) (o.rep_unique m (mem_contacts.mp r).1 c)

theorem touch_subcontacts (o : Product F S P) (m : Pending F S P t)
    (l : u ∈ both F S P) (a : Touch t u) : contacts S t ⊆ contacts S u := by
  intro i b
  have c := (mem_contacts.mp b).1
  apply mark_contact o l c
  by_contra ng
  have k : i.1 ⊆ t \ u := fun x h =>
    mem_sdiff.mpr ⟨m.rep o b h,fun d => ng ⟨x,mem_inter.mpr ⟨h,d⟩⟩⟩
  have g := (card_le_card k).trans (a.one (o.size _ m.1))
  rw [(o.single _ c).left] at g
  omega

theorem two_distinct (o : Product F S P) (m : t ∈ both F S P)
    (l : u ∈ both F S P) (n : t ≠ u) : Avoid t u := by
  apply not_touch.mp
  intro a
  obtain ⟨p,d⟩ := mem_both.mp m
  obtain ⟨i,j,k,e⟩ := card_eq_two.mp d
  have b : i ∈ contacts S t := by rw [e];simp
  have c : j ∈ contacts S t := by rw [e];simp
  have v := touch_subcontacts o p l a
  exact n ((p.exactly o b c k).2.2.trans
    ((mem_both.mp l).1.exactly o (v b) (v c) k).2.2.symm)

theorem lone_separate (o : Product F S P) (m : t ∈ lone F S P i)
    (l : u ∈ both F S P) (n : i ∉ contacts S u) : Avoid t u :=
  not_touch.mp fun a => n (touch_subcontacts o (mem_lone.mp m).1 l a
    (by rw [(mem_lone.mp m).2];simp))

theorem Interval.shared (h : Interval F S P B I) (o : Product F S P)
    (p : Paths Reciprocal S) (m : t ∈ B) (l : u ∈ B) (n : t ≠ u)
    (a : i ∈ contacts S t) (b : i ∈ contacts S u) : ¬Compatible P t u := by
  have k : i ∈ I := by
    by_contra ng
    have e := h.outer_unique o p (mem_sdiff.mpr ⟨mem_vertices.mpr ⟨_,m,a⟩,ng⟩)
    exact n (card_le_one.mp e.le _ (mem_incident.mpr ⟨m,a⟩) _ (mem_incident.mpr ⟨l,b⟩))
  exact (ticket_only (h.rows m) a
    ((h.joins i k).same o h.rows (h.rows m) (h.rows l) a b)).resolve_left n

end Representatives.Positions
