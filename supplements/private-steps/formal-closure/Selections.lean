module

public import Encoding
import all PrivateDirections

/-! Convert private candidate lists to words. A mark records a block by a single position. -/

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

def Block (k : ℕ) (F M : Finset (Row α)) (t u p v q : Row α) :=
  Own k M t v ∧ u ≠ v ∧ Sits k F M v ∧ Candidate k F M t v q ∧ Touch k p q

def Clear (k : ℕ) (F M : Finset (Row α)) (t u p : Row α) :=
  Candidate k F M t u p ∧ ¬∃ v q, Block k F M t u p v q

def live (k : ℕ) (F M : Finset (Row α)) (t u : Row α) :=
  (choices k F M t u).filter fun p => ¬∃ v q, Block k F M t u p v q

def wordOf (k : ℕ) (M : Finset (Row α)) (t u p : Row α) :=
  (code k M t u p).word

def index (k : ℕ) (F M : Finset (Row α)) (t u : Row α) :=
  (live k F M t u).image (wordOf k M t u)

def decode (k : ℕ) (F M : Finset (Row α)) (t u z : Row α) : Row α :=
  if g : ∃ p, Clear k F M t u p ∧ wordOf k M t u p = z then g.choose else ∅

def bad (k : ℕ) (F M : Finset (Row α)) (t u v z : Row α) :=
  Touch k (decode k F M t u z) (decode k F M t v z)

def paint (k : ℕ) (F M : Finset (Row α)) (t u z : Row α) :=
  (code k M t u (decode k F M t u z)).pigment

def Mark (k : ℕ) (F M : Finset (Row α)) (t u : Row α) (a : α) :=
  ∃ p v q, Candidate k F M t u p ∧ Block k F M t u p v q ∧ a = gone t v

structure Ready (k : ℕ) (F M : Finset (Row α)) (t : Row α) (I : Finset (Row α)) : Prop where
  own : ∀ u ∈ I, Own k M t u
  many : ∀ u ∈ I, ¬Sits k F M u
  live : ∀ u ∈ I, ∃ p, Clear k F M t u p
  marked : ∀ u ∈ I, ∀ p, Clear k F M t u p → (∀ q, Clear k F M t u q → q = p) →
    ∃ a ∈ wordOf k M t u p, Mark k F M t u a

omit [Nonempty α] in
theorem mem_live : p ∈ live k F M t u ↔ Clear k F M t u p := by
  rw [live,mem_filter,mem_choices]
  rfl

theorem mem_index : z ∈ index k F M t u ↔
    ∃ p, Clear k F M t u p ∧ wordOf k M t u p = z := by
  simp only [index,mem_image,mem_live]

theorem decoded (hz : z ∈ index k F M t u) :
    Clear k F M t u (decode k F M t u z) ∧ wordOf k M t u (decode k F M t u z) = z := by
  have g := mem_index.mp hz
  rw [decode,dite_eq_left g]
  exact g.choose_spec

theorem Frame.inverse (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (x : Clear k F M t u p) :
    decode k F M t u (wordOf k M t u p) = p := by
  have e := decoded (mem_index.mpr ⟨p,x,rfl⟩)
  exact h.word_inj ht oi e.1.1 x.1 e.2

theorem Frame.singleton (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (s : #(index k F M t u) = 1) (x : Clear k F M t u p) (y : Clear k F M t u q) : p = q :=
  h.word_inj ht oi x.1 y.1 (card_le_one.mp s.le _ (mem_index.mpr ⟨p,x,rfl⟩)
    _ (mem_index.mpr ⟨q,y,rfl⟩))

theorem Frame.marked_forced (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (x : Candidate k F M t u p) (y : Candidate k F M t v q)
    (mi : Mark k F M t u a) (mj : Mark k F M t v a)
    (i : a ∈ wordOf k M t u p) (j : a ∈ wordOf k M t v q)
    (z : (code k M t u p).pigment a = (code k M t v q).pigment a) : u = v := by
  obtain ⟨r,l,b,hr,⟨ol,ul,ls,hb,rb⟩,rfl⟩ := mi
  obtain ⟨s,m,c,hs,⟨om,vm,_,hc,sc⟩,e⟩ := mj
  obtain rfl := h.holes ht ol om e
  obtain rfl := ls.unique hb.1 hc.1
  have r1 := (h.coded ht oi ol ul hr hb).mp rb
  have s1 := (h.coded ht oj ol vm hs hb).mp sc
  have f := (h.line oi.1 hr.1 x.1 t).same_pigment (h.good ht oi hr) (h.good ht oi x)
    (r1.word_eq.symm ▸ (code k M t l b).root) i
  have g := (h.line oj.1 hs.1 y.1 t).same_pigment (h.good ht oj hs) (h.good ht oj y)
    (s1.word_eq.symm ▸ (code k M t l b).root) j
  exact h.holes ht oi oj (r1.forced s1 (f.trans (z.trans g.symm)) (h.good ht oj hs))

end PrivateCover.Full
