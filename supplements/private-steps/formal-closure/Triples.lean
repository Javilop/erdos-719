module

public import Crossing
import all PrivateDirections

/-! Slot and incidence facts about codes. The first symbol always labels the owner. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

@[ext] structure Code (α : Type*) where
  tag : α
  del : α
  tip : α

namespace Code
variable {x y z w v : Code α}

def Good (x : Code α) := x.tag ≠ x.del ∧ x.tag ≠ x.tip ∧ x.del ≠ x.tip

def word (x : Code α) : Finset α := {x.tag,x.del,x.tip}

def pigment (x : Code α) (a : α) : Bool := decide (x.tip = a)

def Line (x y : Code α) := x.tag = y.tag ∧ (x.del = y.del ∨ x.tip = y.tip)

def A (x y : Code α) := x.tip = y.tag ∧ y.tip = x.tag ∧ x.del = y.del
def B (x y : Code α) := x.del = y.tag ∧ y.del = x.tag ∧ x.tip = y.tip
def Meet (x y : Code α) := x.A y ∨ x.B y

theorem mem_word : a ∈ x.word ↔ a = x.tag ∨ a = x.del ∨ a = x.tip := by
  simp only [word,mem_insert,mem_singleton]

theorem Good.card (h : x.Good) : #x.word = 3 := by
  simp [word,h.1,h.2.1,h.2.2]

theorem root (x : Code α) : x.tag ∈ x.word := mem_word.mpr (.inl rfl)

omit [DecidableEq α] in
theorem Meet.swap (h : x.Meet y) : y.Meet x :=
  h.imp (fun g => ⟨g.2.1,g.1,g.2.2.symm⟩) fun g => ⟨g.2.1,g.1,g.2.2.symm⟩

theorem Meet.word_eq (h : x.Meet y) : x.word = y.word := by
  ext a
  simp only [mem_word]
  unfold Meet A B at h
  grind only

theorem Line.inter (l : x.Line y) (a : x.Good) : 2 ≤ #(x.word ∩ y.word) := by
  rcases l with ⟨e,m|m⟩
  · have s : ({x.tag,x.del} : Finset α) ⊆ x.word ∩ y.word := by
      intro i g
      simp only [mem_insert,mem_singleton] at g
      simp only [mem_inter,mem_word]
      grind only
    exact (by simp [a.1] : 2 ≤ #({x.tag,x.del} : Finset α)).trans (card_le_card s)
  · have s : ({x.tag,x.tip} : Finset α) ⊆ x.word ∩ y.word := by
      intro i g
      simp only [mem_insert,mem_singleton] at g
      simp only [mem_inter,mem_word]
      grind only
    exact (by simp [a.2.1] : 2 ≤ #({x.tag,x.tip} : Finset α)).trans (card_le_card s)

theorem Line.inj (l : x.Line y) (a : x.Good) (_b : y.Good) (h : x.word = y.word) : x = y := by
  have p := mem_word.mp (h ▸ (mem_word.mpr (.inr (.inl rfl)) : x.del ∈ x.word)
    : x.del ∈ y.word)
  have q := mem_word.mp (h ▸ (mem_word.mpr (.inr (.inr rfl)) : x.tip ∈ x.word)
    : x.tip ∈ y.word)
  unfold Good at a
  unfold Line at l
  exact Code.ext (by grind only) (by grind only) (by grind only)

theorem Line.same_pigment (l : x.Line y) (a : x.Good) (b : y.Good) (g : i ∈ x.word)
    (j : i ∈ y.word) : x.pigment i = y.pigment i := by
  rw [mem_word] at g j
  unfold Line at l
  unfold Good at a b
  simp only [pigment,decide_eq_decide]
  grind only

theorem Meet.same_pigment (h : x.Meet y)
    (e : x.tag ≠ i) (f : y.tag ≠ i) : x.pigment i = y.pigment i := by
  unfold Meet A B at h
  simp only [pigment,decide_eq_decide]
  grind only

omit [DecidableEq α] in
theorem triangle (a : x.Good) (b : y.Good) (p : x.Meet y)
    (q : x.Meet z) : ¬ y.Meet z := by
  intro r
  unfold Good at a b
  unfold Meet A B at p q r
  grind only

omit [DecidableEq α] in
theorem Meet.opposite (x₁ : x.Meet z) (x₂ : y.Meet z) (h : x.tag ≠ y.tag) :
    (x.A z ∧ y.B z) ∨ (x.B z ∧ y.A z) := by
  unfold Meet A B at *
  grind only

theorem Meet.forced (a : x.Meet z) (b : y.Meet z)
    (c : x.pigment z.tag = y.pigment z.tag) (g : y.Good) : x.tag = y.tag := by
  simp only [pigment,decide_eq_decide] at c
  unfold Good at g
  unfold Meet A B at a b
  grind only

omit [DecidableEq α] in
theorem Meet.unique (a : x.Meet z) (b : y.Meet z) (f : x.tag = y.tag) (g : z.Good) :
    x = y := by
  unfold Good at g
  unfold Meet A B at a b
  exact Code.ext f (by grind only) (by grind only)

omit [DecidableEq α] in
theorem survive (a : x.Meet z) (b : y.Meet z) (g : z.Good) (l : x.Line w) (i : y.Line v)
    (h : w.Good) (j : v.Good) (r : x ≠ w) (s : y ≠ v) : ¬ w.Meet v := by
  intro m
  have n : x.del ≠ w.del ∨ x.tip ≠ w.tip := by
    by_contra ng
    exact r (Code.ext l.1 (by grind only) (by grind only))
  have o : y.del ≠ v.del ∨ y.tip ≠ v.tip := by
    by_contra ng
    exact s (Code.ext i.1 (by grind only) (by grind only))
  unfold Good at g h j
  unfold Line at l i
  unfold Meet A B at a b m
  grind only

end Code

end PrivateCover.Full
