module

public import PositionCore

/-! The interval criterion and the exact minimum deletion theorem. No acyclicity hypothesis enters this version. -/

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

def beta (F : Family α) (S P : Parts α) :=
  #(criticalSets (slots F S P) (both F S P))

def Intervals (F : Family α) (S P : Parts α) (C : Finset (Family α)) :=
  Separated C ∧ ∀ B ∈ C, Bad F S P B

theorem delete_iff (o : Product F S P) (s : Stable F S P)
    (a : R ⊆ both F S P) :
    (∃ f, Assignment F S P R f) ↔ ∀ B, Bad F S P B → ∃ t ∈ B, t ∈ R :=
  (assignment_match o s a).trans (enough_criterion o)

theorem interval_criterion (o : Product F S P) (s : Stable F S P) :
    (∃ f, Assignment F S P ∅ f) ↔ ∀ B, ¬Bad F S P B := by
  rw [delete_iff o s (empty_subset _)]
  simp

theorem beta_attained (o : Product F S P) :
    ∃ C, Intervals F S P C ∧ #C = beta F S P := by
  refine ⟨_,⟨(slot_limit o).separated,?_⟩,rfl⟩
  intro B m
  obtain ⟨a,b⟩ := mem_critical.mp m
  exact b.bad o a

theorem beta_maximum (o : Product F S P) {C : Finset (Family α)} (h : Intervals F S P C) :
    #C ≤ beta F S P := by
  obtain ⟨_,_,a,b⟩ := (slot_limit o).optimum
  exact (h.1.cost (fun _ m => (h.2 _ m).small o) b).trans a.le

theorem beta_minimum (o : Product F S P) (a : R ⊆ both F S P) (d : Assignment F S P R assign) :
    beta F S P ≤ #R := by
  obtain ⟨_,h,e⟩ := beta_attained o
  exact e.symm.le.trans (h.1.cost (fun _ m => (h.2 _ m).small o) (enough_of_assignment a d))

theorem beta_deletion (o : Product F S P) (s : Stable F S P) :
    ∃ R ⊆ both F S P, #R = beta F S P ∧ ∃ f, Assignment F S P R f := by
  obtain ⟨R,a,b,d⟩ := (slot_limit o).optimum
  exact ⟨R,a,b,assignment_of_enough o s d⟩

theorem beta_bound (o : Product F S P) (n : #S + #P = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F + beta F S P := by
  obtain ⟨R,_,a,_,d⟩ := beta_deletion o (maximum_stable o n)
  rw [←a]
  exact assigned_bound o d n

theorem no_bad_bound (o : Product F S P) (n : #S + #P = packingNumber F)
    (a : ∀ B, ¬Bad F S P B) : coverNumber F ≤ 3 * packingNumber F := by
  obtain ⟨_,h⟩ := (interval_criterion o (maximum_stable o n)).mpr a
  exact assigned_bound o h n

end Representatives.Positions
