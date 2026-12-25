module

public import PeelCover
public import RoutingChoice
import all PrivateDirections

/-! The exact local hypothesis. A connected triple is specified by its centre and its two private contacts. No condition is imposed on an isolated pair. -/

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

def Sits (k : ℕ) (F M : Finset (Row α)) (u : Row α) := ∃ p, Single k F M u p

def Link (k : ℕ) (F M : Finset (Row α)) (u v : Row α) :=
  ∃ p q, Private k F M u p ∧ Private k F M v q ∧ Touch k p q

def Local (k : ℕ) (F M D : Finset (Row α)) :=
  ∀ u ∈ M \ D, ∀ v ∈ M \ D, ∀ w ∈ M \ D, u ≠ v → u ≠ w → v ≠ w →
    Link k F M u v → Link k F M u w →
    (Sits k F M u ∨ Sits k F M v ∨ Sits k F M w) →
    Tested k (remaining k F (M \ {u,v,w})) {u,v,w}

def Active (k : ℕ) (F M : Finset (Row α)) :=
  ∀ u ∈ M, ∀ v ∈ M, ∀ w ∈ M, u ≠ v → u ≠ w → v ≠ w →
    Link k F M u v → Link k F M u w →
    (Sits k F M u ∨ Sits k F M v ∨ Sits k F M w) →
    Tested k (remaining k F (M \ {u,v,w})) {u,v,w}

structure Frame (k : ℕ) (F M : Finset (Row α)) : Prop where
  rank : 3 ≤ k
  size : ∀ u ∈ F, #u = k
  sub : M ⊆ F
  pk : Packing k M
  mx : Maximum k F M
  positive : Positive k F M
  active : Active k F M

def Target (F M : Finset (Row α)) (t : Row α) := t ∈ F ∧ t ∉ M

def Own (k : ℕ) (M : Finset (Row α)) (t u : Row α) := u ∈ M ∧ Touch k u t

def Candidate (k : ℕ) (F M : Finset (Row α)) (t u p : Row α) :=
  Private k F M u p ∧ Avoid k p t

def owners (k : ℕ) (M : Finset (Row α)) (t : Row α) :=
  M.filter fun u => Touch k u t

def lists (k : ℕ) (F M : Finset (Row α)) (u : Row α) :=
  F.filter fun p => Private k F M u p

def choices (k : ℕ) (F M : Finset (Row α)) (t u : Row α) :=
  (lists k F M u).filter fun p => Avoid k p t

def singles (k : ℕ) (F M : Finset (Row α)) := M.filter (Sits k F M)

def rich (k : ℕ) (F M : Finset (Row α)) := M \ singles k F M

theorem mem_owners : u ∈ owners k M t ↔ Own k M t u := mem_filter
theorem mem_lists : p ∈ lists k F M u ↔ Private k F M u p :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩
theorem mem_choices : p ∈ choices k F M t u ↔ Candidate k F M t u p := by
  rw [choices,mem_filter,mem_lists]
  rfl
theorem mem_singles : u ∈ singles k F M ↔ u ∈ M ∧ Sits k F M u := mem_filter
theorem mem_rich : u ∈ rich k F M ↔ u ∈ M ∧ ¬Sits k F M u := by
  simp only [rich,mem_sdiff,mem_singles]
  exact ⟨fun h => ⟨h.1,fun v => h.2 ⟨h.1,v⟩⟩,fun h => ⟨h.1,fun v => h.2 v.2⟩⟩

theorem own_ne (h : Target F M t) (v : Own k M t u) : u ≠ t :=
  fun p => h.2 (p ▸ v.1)

theorem private_ne (h : u ∈ M) (v : Private k F M u p) : u ≠ p :=
  fun e => v.2.1 (e ▸ h)

theorem not_touch : ¬Touch k u v ↔ Avoid k u v := by
  unfold Touch Avoid
  omega

theorem disjoint_tests (h : Touch k u v) (a : Avoid k u v) : False :=
  not_touch.mpr a h

theorem Link.reverse (h : Link k F M u v) : Link k F M v u := by
  obtain ⟨p,q,a,b,c⟩ := h
  exact ⟨q,p,b,a,rev c⟩

theorem Sits.unique (h : Sits k F M u) (a : Private k F M u p) (b : Private k F M u q) :
    p = q := by
  obtain ⟨_,_,x⟩ := h
  exact (x p a).trans (x q b).symm

theorem Sits.only (h : Sits k F M u) (a : Private k F M u p) :
    Single k F M u p := ⟨a,fun _ b => h.unique b a⟩

theorem Frame.rep_size (h : Frame k F M) (a : u ∈ M) : #u = k := h.size _ (h.sub a)
theorem Frame.private_size (h : Frame k F M) (a : Private k F M u p) : #p = k := h.size _ a.1
theorem Frame.target_size (h : Frame k F M) (a : Target F M t) : #t = k := h.size _ a.1

theorem private_neighbour (hp : Private k F M u p)
    (b : v ∈ M) (q : Private k F M v p) : u = v := by
  by_contra e
  exact disjoint_tests (rev q.2.2.1) (hp.2.2.2 v b (Ne.symm e))

end PrivateCover.Full
