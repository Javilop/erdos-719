module

public import PositionDouble
public import PositionTransversal

/-! An open endpoint is a legal choice against all forced rows. Two incompatible rows incident to the same endpoint compete for one resource. -/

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

abbrev Slot (α : Type*) := Part α × Family α

variable {z₀ z₁ : Slot α}

def OpenEnd (F : Family α) (S P : Parts α) (t : Row α) (i : Part α) :=
  ∀ u ∈ lone F S P i, Compatible P t u

def ends (F : Family α) (S P : Parts α) (t : Row α) :=
  (contacts S t).filter (OpenEnd F S P t)

def ticket (F : Family α) (S P : Parts α) (t : Row α) (i : Part α) : Slot α :=
  (i, (both F S P).filter fun u => i ∈ contacts S u ∧ (u = t ∨ ¬Compatible P u t))

def slots (F : Family α) (S P : Parts α) (t : Row α) :=
  (ends F S P t).image (ticket F S P t)

theorem Compatible.symm (h : Compatible P t u) : Compatible P u t := by
  rcases h with d | ⟨g,m,x,a,y,b,n,v,w⟩
  · exact .inl d.flip
  exact .inr ⟨g,m,y,b,x,a,n.symm,w,v⟩

theorem mem_ends : i ∈ ends F S P t ↔ i ∈ contacts S t ∧ OpenEnd F S P t i := mem_filter

theorem mem_slots :
    z₀ ∈ slots F S P t ↔ z₀.1 ∈ ends F S P t ∧ z₀ = ticket F S P t z₀.1 := by
  constructor
  · intro l
    obtain ⟨i,m,rfl⟩ := mem_image.mp l
    exact ⟨m,rfl⟩
  exact fun h => mem_image.mpr ⟨_,h.1,h.2.symm⟩

theorem ticket_only (m : t ∈ both F S P) (a : i ∈ contacts S t)
    (e : ticket F S P t i = ticket F S P u i) : t = u ∨ ¬Compatible P t u := by
  have b : t ∈ (ticket F S P t i).2 := mem_filter.mpr ⟨m,a,.inl rfl⟩
  rw [e] at b
  exact (mem_filter.mp b).2.2

theorem same_ticket (o : Product F S P) (m : t ∈ both F S P) (l : u ∈ both F S P)
    (a : i ∈ contacts S t) (b : i ∈ contacts S u) (d : ¬Compatible P t u) :
    ticket F S P t i = ticket F S P u i := by
  by_cases n : t = u
  · rw [n]
  refine Prod.ext rfl ?_
  ext w
  simp only [ticket,mem_filter]
  constructor
  · rintro ⟨k,c,_⟩
    refine ⟨k,c,?_⟩
    rcases third (both_limit o (mem_contacts.mp a).1) (mem_filter.mpr ⟨m,a⟩)
        (mem_filter.mpr ⟨l,b⟩) n (mem_filter.mpr ⟨k,c⟩) with rfl | rfl
    · exact .inr d
    exact .inl rfl
  rintro ⟨k,c,_⟩
  refine ⟨k,c,?_⟩
  rcases third (both_limit o (mem_contacts.mp a).1) (mem_filter.mpr ⟨m,a⟩)
      (mem_filter.mpr ⟨l,b⟩) n (mem_filter.mpr ⟨k,c⟩) with rfl | rfl
  · exact .inl rfl
  exact .inr (fun q => d q.symm)

theorem slot_limit (o : Product F S P) :
    Limited (slots F S P) (both F S P) := by
  intro z
  let X := (both F S P).filter fun t => z ∈ slots F S P t
  have h : X ⊆ (both F S P).filter fun t => z.1 ∈ contacts S t := by
    intro t l
    obtain ⟨m,c⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨m,(mem_ends.mp (mem_slots.mp c).1).1⟩
  by_cases a : X.Nonempty
  · obtain ⟨t,m⟩ := a
    exact (card_le_card h).trans (both_limit o (mem_contacts.mp (mem_filter.mp (h m)).2).1)
  change #X ≤ 2
  rw [not_nonempty_iff_eq_empty.mp a,card_empty]
  decide

end Representatives.Positions
