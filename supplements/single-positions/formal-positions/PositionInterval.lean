module

public import PositionMatchRows

/-! An interval is a connected chain of two-choice rows joined at incompatible contacts. The linkage set records the internal vertices. Omitted incidences are the two outer ends. -/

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

def Link (S P L : Parts α) (t u : Row α) :=
  ∃ i ∈ L, i ∈ contacts S t ∧ i ∈ contacts S u ∧ ¬Compatible P t u

def Cross (S P : Parts α) (B : Family α) (i : Part α) :=
  ∃ t ∈ B, ∃ u ∈ B, t ≠ u ∧ i ∈ contacts S t ∧ i ∈ contacts S u ∧ ¬Compatible P t u

def BlockEnd (F : Family α) (S P : Parts α) (t : Row α) (i : Part α) :=
  ∃ u ∈ lone F S P i, ¬Compatible P t u

structure Interval (F : Family α) (S P : Parts α) (B : Family α) (I : Parts α) : Prop where
  rows : B ⊆ both F S P
  joins : ∀ i ∈ I, Cross S P B i
  connected : ConnectedBy (Link S P I) B
  count : #I + 1 = #B

def Bad (F : Family α) (S P : Parts α) (B : Family α) :=
  ∃ I, Interval F S P B I ∧
    ∀ t ∈ B, ∀ i ∈ contacts S t, i ∉ I → BlockEnd F S P t i

theorem block_iff : BlockEnd F S P t i ↔ ¬OpenEnd F S P t i := by
  unfold BlockEnd OpenEnd
  push Not
  rfl

theorem Cross.same (o : Product F S P) (h : Cross S P B i) (d : B ⊆ both F S P)
    (m : t ∈ both F S P) (l : u ∈ both F S P) (a : i ∈ contacts S t) (b : i ∈ contacts S u) :
    ticket F S P t i = ticket F S P u i := by
  obtain ⟨v,p,w,q,n,r,s,k⟩ := h
  have f : ∀ y ∈ both F S P, i ∈ contacts S y → ticket F S P y i = ticket F S P v i := by
    intro y c e
    rcases third (both_limit o (mem_contacts.mp a).1) (mem_filter.mpr ⟨d p,r⟩)
        (mem_filter.mpr ⟨d q,s⟩) n (mem_filter.mpr ⟨c,e⟩) with rfl | rfl
    · rfl
    exact (same_ticket o (d p) (d q) r s k).symm
  exact (f t m a).trans (f u l b).symm

theorem Cross.unique (o : Product F S P) (h : Cross S P B i) (d : B ⊆ both F S P)
    {z v : Slot α} (a : z ∈ B.biUnion (slots F S P))
    (b : v ∈ B.biUnion (slots F S P)) (e : z.1 = i) (f : v.1 = i) : z = v := by
  obtain ⟨t,m,w⟩ := mem_biUnion.mp a
  obtain ⟨u,l,x⟩ := mem_biUnion.mp b
  obtain ⟨y,k⟩ := mem_slots.mp w
  obtain ⟨p,q⟩ := mem_slots.mp x
  rw [e] at y k
  rw [f] at p q
  exact k.trans ((h.same o d (d m) (d l) (mem_ends.mp y).1 (mem_ends.mp p).1).trans q.symm)

theorem Bad.small (o : Product F S P) (h : Bad F S P B) :
    B ⊆ both F S P ∧ Small (slots F S P) B := by
  obtain ⟨I,d,b⟩ := h
  have k : ∀ z ∈ B.biUnion (slots F S P), z.1 ∈ I := by
    intro z m
    obtain ⟨t,l,x⟩ := mem_biUnion.mp m
    obtain ⟨a,p⟩ := mem_ends.mp (mem_slots.mp x).1
    by_contra ng
    exact (block_iff.mp (b t l _ a ng)) p
  have c := card_le_card_of_injOn Prod.fst k
    (fun z m v l e => (d.joins _ (k z m)).unique o d.rows m l rfl e.symm)
  refine ⟨d.rows,?_⟩
  unfold Small
  rw [←d.count]
  omega

end Representatives.Positions
