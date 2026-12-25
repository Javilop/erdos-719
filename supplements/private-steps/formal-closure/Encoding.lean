module

public import Triples
import all PrivateDirections

/-! Encode external points by the tags of owners using them, leaving all other points unchanged. -/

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

def Pin (k : ℕ) (M : Finset (Row α)) (t : Row α) (e : α) :=
  ∃ v, Own k M t v ∧ e = gone v t

def encode (k : ℕ) (M : Finset (Row α)) (t : Row α) (e : α) : α :=
  if g : Pin k M t e then gone t g.choose else e

def code (k : ℕ) (M : Finset (Row α)) (t u p : Row α) : Code α :=
  ⟨gone t u,gone u p,encode k M t (gone p u)⟩

theorem encoded_cases (k : ℕ) (M : Finset (Row α)) (t : Row α) (e : α) :
    encode k M t e = e ∨
      ∃ v, Own k M t v ∧ e = gone v t ∧ encode k M t e = gone t v := by
  by_cases g : Pin k M t e
  · exact .inr ⟨g.choose,g.choose_spec.1,g.choose_spec.2,by rw [encode,dite_eq_left g]⟩
  exact .inl (by rw [encode,dite_eq_right g])

theorem Frame.encoded (h : Frame k F M) (ht : Target F M t) (v : Own k M t u) :
    encode k M t (gone u t) = gone t u := by
  have g : Pin k M t (gone u t) := ⟨u,v,rfl⟩
  rw [encode,dite_eq_left g,h.pins ht g.choose_spec.1 v g.choose_spec.2.symm]

theorem Frame.encode_inj (h : Frame k F M) (ht : Target F M t) (x : e ∉ t) (y : f ∉ t) :
    encode k M t e = encode k M t f ↔ e = f := by
  refine ⟨fun z => ?_,fun z => congrArg (encode k M t) z⟩
  rcases encoded_cases k M t e with a | ⟨u,b,c,d⟩ <;>
      rcases encoded_cases k M t f with g | ⟨v,i,j,l⟩
  · exact a.symm.trans (z.trans g)
  · exact False.elim (x ((a.symm.trans (z.trans l)).symm ▸ (h.moveTarget ht i).lost.1))
  · exact False.elim (y ((g.symm.trans (z.symm.trans d)).symm ▸ (h.moveTarget ht b).lost.1))
  have p := h.holes ht b i (d.symm.trans (z.trans l))
  rw [c,j,p]

theorem Frame.tip_pin (h : Frame k F M) (ht : Target F M t) (v : Own k M t u) (x : e ∉ t) :
    encode k M t e = gone t u ↔ e = gone u t := by
  rw [← h.encoded ht v,h.encode_inj ht x (h.moveTarget ht v).fresh.2]

theorem Frame.good (h : Frame k F M) (ht : Target F M t) (v : Own k M t u)
    (x : Candidate k F M t u p) : (code k M t u p).Good := by
  have z := h.pivot ht v x
  refine ⟨z.ad, fun y => z.be (((h.tip_pin ht v z.beyond).mp y.symm).symm), ?_⟩
  intro l
  change gone u p = encode k M t (gone p u) at l
  rcases encoded_cases k M t (gone p u) with a | ⟨r,b,c,d⟩
  · exact z.beyond (l.trans a ▸ z.within)
  have e : r ≠ u := fun ru => z.be ((ru ▸ c : gone p u = gone u t).symm)
  exact z.exclude (h.rep_size b.1) (h.moveTarget ht b) (x.1.2.2.2 _ b.1 e) (l.trans d) c

theorem Frame.line (h : Frame k F M) (v : u ∈ M) (x : Private k F M u p)
    (y : Private k F M u q) (t : Row α) :
    (code k M t u p).Line (code k M t u q) :=
  ⟨rfl,(h.matching v x y).imp_right (congrArg (encode k M t))⟩

theorem Frame.code_inj (h : Frame k F M) (ht : Target F M t) (v : Own k M t u)
    (x : Candidate k F M t u p) (y : Candidate k F M t u q)
    (eq : code k M t u p = code k M t u q) : p = q := by
  have d : gone u p = gone u q := congrArg Code.del eq
  have e := (h.encode_inj ht (h.pivot ht v x).beyond (h.pivot ht v y).beyond).mp
    (congrArg Code.tip eq)
  have j := h.movePrivate v.1 x.1
  rw [d,e] at j
  exact j.same (h.movePrivate v.1 y.1)

theorem Frame.word_inj (h : Frame k F M) (ht : Target F M t) (v : Own k M t u)
    (x : Candidate k F M t u p) (y : Candidate k F M t u q)
    (eq : (code k M t u p).word = (code k M t u q).word) : p = q :=
  h.code_inj ht v x y ((h.line v.1 x.1 y.1 t).inj (h.good ht v x) (h.good ht v y) eq)

theorem Frame.coded (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (ne : u ≠ v) (hp : Candidate k F M t u p)
    (hq : Candidate k F M t v q) :
    Touch k p q ↔ (code k M t u p).Meet (code k M t v q) := by
  rw [h.crossing ht oi oj ne hp hq]
  unfold Swaps Code.Meet Code.A Code.B code
  dsimp only
  rw [h.tip_pin ht oj (h.pivot ht oi hp).beyond,h.tip_pin ht oi (h.pivot ht oj hq).beyond,
    h.encode_inj ht (h.pivot ht oi hp).beyond (h.pivot ht oj hq).beyond]

theorem Frame.per_opponent (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (ne : u ≠ v) (hp : Candidate k F M t u p)
    (hq : Candidate k F M t u q) (hr : Candidate k F M t v r)
    (a : Touch k p r) (b : Touch k q r) : p = q :=
  h.code_inj ht oi hp hq (((h.coded ht oi oj ne hp hr).mp a).unique
    ((h.coded ht oi oj ne hq hr).mp b) rfl (h.good ht oj hr))

end PrivateCover.Full
