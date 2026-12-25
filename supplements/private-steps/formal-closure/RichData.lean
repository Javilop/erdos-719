module

public import Bills
import all PrivateDirections

/-! Rich books, their two-tip envelopes, and the precise local purchasing obligation. -/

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

variable [Nonempty α]

def Double (k : ℕ) (F M : Finset (Row α)) (u p q : Row α) :=
  Private k F M u p ∧ Private k F M u q ∧ p ≠ q ∧
  gone u p = gone u q ∧ ∀ z, Private k F M u z → z = p ∨ z = q

def Twin (k : ℕ) (F M : Finset (Row α)) (u : Row α) := ∃ p q, Double k F M u p q

def coverRow (u p q : Row α) := insert (gone p u) (insert (gone q u) u)

structure Book (k : ℕ) (F M : Finset (Row α)) (H : Row α) (d : α) (u : Row α) : Prop where
  mem : u ∈ M
  base : d ∈ u
  sub : u ⊆ H
  size : #(H \ u) = 2
  tip : ∀ e ∈ H \ u, ∃ p, Private k F M u p ∧ Move u p d e

def Donates (k : ℕ) (F M : Finset (Row α)) (v u : Row α) :=
  v ≠ u ∧ ∃ H d, Book k F M H d u ∧ Book k F M H d v

def Almost (u : Row α) (A : Finset (Row α)) :=
  ∃ b ∈ u, ∀ e ∈ u, e ≠ b → u.erase e ∈ A

structure RichPaid (k : ℕ) (F M : Finset (Row α)) (u : Row α) (A : Finset (Row α)) : Prop where
  rep : Hits A u
  supply : ∀ t, Target F M t → Own k M t u → ¬Hits A t → Supplies k F M t u
  marked : k = 3 → ∀ p q, Private k F M u p → Private k F M u q → p ≠ q →
    (∀ z, Private k F M u z → z = p ∨ z = q) → u.erase (gone u p) ∈ A
  extra : Twin k F M u → (¬∃ v, Donates k F M v u) → Almost u A

def Normal (k : ℕ) (F M : Finset (Row α)) (u : Row α) :=
  ∃ A, Faces k A ∧ #A ≤ k - 1 ∧ RichPaid k F M u A

def hard (k : ℕ) (F M : Finset (Row α)) :=
  (rich k F M).filter fun u => ¬ Normal k F M u

theorem mem_hard : u ∈ hard k F M ↔ u ∈ rich k F M ∧ ¬ Normal k F M u := mem_filter

theorem RichPaid.more (x : RichPaid k F M u A) (s : A ⊆ B) : RichPaid k F M u B := by
  refine ⟨hit_mono x.rep s,fun _ a b g => x.supply _ a b (fun e => g (hit_mono e s)),
    fun y _ _ j i n g => s (x.marked y _ _ j i n g),?_⟩
  intro t n
  obtain ⟨i,l,j⟩ := x.extra t n
  exact ⟨i,l,fun _ e z => s (j _ e z)⟩

theorem Double.symm (x : Double k F M u p q) : Double k F M u q p :=
  ⟨x.2.1,x.1,x.2.2.1.symm,x.2.2.2.1.symm,fun _ e => (x.2.2.2.2 _ e).symm⟩

theorem Double.distinct (x : Double k F M u p q) (h : Frame k F M) (a : u ∈ M) :
    gone p u ≠ gone q u :=
  fun l => x.2.2.1 (h.slot_eq a x.1 x.2.1 false x.2.2.2.1 l)

theorem Double.slots (x : Double k F M u p q) (y : Private k F M u z) : gone u z = gone u p :=
  (x.2.2.2.2 _ y).elim (fun e => e ▸ rfl) (fun e => e ▸ x.2.2.2.1.symm)

theorem Twin.same (x : Twin k F M u) (p' : Private k F M u p)
    (q' : Private k F M u q) : gone u p = gone u q := by
  obtain ⟨_,_,a⟩ := x
  exact (a.slots p').trans (a.slots q').symm

theorem Double.tips (x : Double k F M u p q) (h : Frame k F M) (a : u ∈ M) :
    coverRow u p q \ u = {gone p u,gone q u} := by
  have i := (h.movePrivate a x.1).fresh.2
  have j := (h.movePrivate a x.2.1).fresh.2
  ext l
  simp only [coverRow,mem_sdiff,mem_insert,mem_singleton]
  grind only

theorem Double.book (x : Double k F M u p q) (h : Frame k F M) (a : u ∈ M) :
    Book k F M (coverRow u p q) (gone u p) u := by
  have m := h.movePrivate a x.1
  refine ⟨a,m.lost.1,fun i b => mem_insert_of_mem (mem_insert_of_mem b),?_,?_⟩
  · rw [x.tips h a]
    simp [x.distinct h a]
  intro e he
  rw [x.tips h a] at he
  rcases mem_insert.mp he with rfl | l
  · exact ⟨_,x.1,m⟩
  rw [mem_singleton.mp l,x.2.2.2.1]
  exact ⟨_,x.2.1,h.movePrivate a x.2.1⟩

omit [Nonempty α] in
theorem Book.rich (x : Book k F M H d u) : u ∈ rich k F M := by
  refine mem_rich.mpr ⟨x.mem,?_⟩
  intro b
  obtain ⟨e,f,n,g⟩ := card_eq_two.mp x.size
  obtain ⟨p,hp,j⟩ := x.tip e (by simp [g])
  obtain ⟨q,hq,i⟩ := x.tip f (by simp [g])
  have : Nonempty α := ⟨e⟩
  obtain rfl := b.unique hp hq
  exact n (j.reverse.gone_eq.symm.trans i.reverse.gone_eq)

omit [Nonempty α] in
theorem Frame.two_private (h : Frame k F M) (a : u ∈ rich k F M) :
    ∃ p q, Private k F M u p ∧ Private k F M u q ∧ p ≠ q := by
  obtain ⟨e,n⟩ := mem_rich.mp a
  obtain ⟨p,x⟩ := h.positive u e
  by_contra ng
  exact n ⟨_,x,fun q y => by_contra fun z => ng ⟨_,_,x,y,Ne.symm z⟩⟩

end PrivateCover.Full
