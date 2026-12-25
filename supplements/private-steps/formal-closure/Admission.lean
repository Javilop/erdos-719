module

public import Selections
import all PrivateDirections

/-! An application of the simultaneous-choice theorem to surviving lists. -/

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

def tracked (k : ℕ) (F M : Finset (Row α)) (t u : Row α) (a : α) :=
  Mark k F M t u a ∧ ∀ z ∈ index k F M t u, a ∈ z

theorem Frame.rules (h : Frame k F M) (ht : Target F M t) (r : Ready k F M t I) :
    Routing.Rules I (index k F M t) (gone t) (bad k F M t)
      (paint k F M t) (tracked k F M t) := by
  constructor
  · intro u hu
    obtain ⟨p,hp⟩ := r.live _ hu
    exact ⟨_,mem_index.mpr ⟨p,hp,rfl⟩⟩
  · exact fun _ a _ b => h.holes ht (r.own _ a) (r.own _ b)
  · intro u hu z hz
    obtain ⟨_,hp,rfl⟩ := mem_index.mp hz
    exact (h.good ht (r.own _ hu) hp.1).card
  · intro u _ z hz
    obtain ⟨p,_,rfl⟩ := mem_index.mp hz
    exact (code k M t u p).root
  · intro u hu z hz w hw
    obtain ⟨_,hp,rfl⟩ := mem_index.mp hz
    obtain ⟨_,hq,rfl⟩ := mem_index.mp hw
    have oi := r.own _ hu
    exact (h.line oi.1 hp.1.1 hq.1.1 t).inter (h.good ht oi hp.1)
  · exact fun _ _ _ _ _ _ _ e => rev e
  · intro u hu v hv w hw uv uw vw z iz jz lz p q s
    have oi := r.own _ hu
    have oj := r.own _ hv
    have ol := r.own _ hw
    have a := (decoded iz).1.1
    have b := (decoded jz).1.1
    have c := (decoded lz).1.1
    exact Code.triangle (h.good ht oi a) (h.good ht oj b)
      ((h.coded ht oi oj uv a b).mp p) ((h.coded ht oi ol uw a c).mp q)
      ((h.coded ht oj ol vw b c).mp s)
  · intro u _ a g v hv e
    obtain ⟨_,w,_,_,b,rfl⟩ := g.1
    exact r.many v hv ((h.holes ht (r.own _ hv) b.1 e).symm ▸ b.2.2.1)
  · intro u hu s z hz
    have d := decoded hz
    obtain ⟨a,i,j⟩ := r.marked u hu _ d.1
      fun _ y => h.singleton ht (r.own _ hu) s y d.1
    have m : a ∈ z := d.2 ▸ i
    exact ⟨a,m,j,fun w hw => (card_le_one.mp s.le z hz w hw) ▸ m⟩
  · intro u hu z hz w hw a az aw
    have oi := r.own _ hu
    have x := decoded hz
    have y := decoded hw
    exact (h.line oi.1 x.1.1.1 y.1.1.1 t).same_pigment
      (h.good ht oi x.1.1) (h.good ht oi y.1.1)
      (show a ∈ wordOf k M t u _ from x.2.symm ▸ az)
      (show a ∈ wordOf k M t u _ from y.2.symm ▸ aw)
  · intro u hu v hv z iz jz ne c _ _ a b
    exact ((h.coded ht (r.own _ hu) (r.own _ hv) ne (decoded iz).1.1
      (decoded jz).1.1).mp c).same_pigment a b
  · intro u hu v hv _ _ z iz w jw a x y c
    have g := decoded iz
    have f := decoded jw
    exact h.marked_forced ht (r.own _ hu) (r.own _ hv) g.1.1 f.1.1 x.1 y.1
      (g.2.symm ▸ x.2 _ iz) (f.2.symm ▸ y.2 _ jw) c

def Plan (k : ℕ) (F M : Finset (Row α)) (t : Row α) (I : Finset (Row α)) :=
  ∃ P : Row α → Row α, (∀ u ∈ I, Clear k F M t u (P u)) ∧
    ∀ u ∈ I, ∀ v ∈ I, u ≠ v → Avoid k (P u) (P v)

theorem Frame.admit_lists (h : Frame k F M) (ht : Target F M t)
    (r : Ready k F M t I) : Plan k F M t I := by
  obtain ⟨f,ok,l⟩ := Routing.simultaneous (h.rules ht r)
  refine ⟨fun u => decode k F M t u (f u),fun _ hu => (decoded (ok _ hu)).1,?_⟩
  intro u hu v hv ne
  apply not_touch.mp
  intro b
  have x := decoded (ok _ hu)
  have y := decoded (ok _ hv)
  have z := (h.coded ht (r.own _ hu) (r.own _ hv) ne x.1.1 y.1.1).mp b
  have e := x.2.symm.trans (z.word_eq.trans y.2)
  exact l _ hu _ hv ne e (show bad k F M t u v (f u) by
    unfold bad
    dsimp only at b
    rw [e] at b ⊢
    exact b)

end PrivateCover.Full
