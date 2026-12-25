module

public import SmallTop
import all PrivateDirections

/-! Distinct representatives inside a two-point extension have disjoint missing pairs. -/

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

def Partner (k : ℕ) (F M : Finset (Row α)) (H : Row α) (d b : α) (u v : Row α) :=
  v ∈ M ∧ u ≠ v ∧ v ⊆ H ∧ ∃ q, Private k F M v q ∧ Move v q d b

theorem Book.out_size (x : Book k F M H d u) (h : Frame k F M) :
    #H = k + 2 := by
  have g := card_sdiff_add_card_eq_card x.sub
  rw [x.size,h.rep_size x.mem] at g
  omega

theorem Frame.complement (h : Frame k F M) (s : #H = k + 2) (a : u ∈ M)
    (b : v ∈ M) (e : u ≠ v) (i : u ⊆ H) (j : v ⊆ H) : H \ v ⊆ u := by
  have m : u ∪ v ⊆ H := union_subset i j
  have g := h.pk u a v b e
  have z := card_union_add_card_inter u v
  have su := h.rep_size a
  have sv := h.rep_size b
  unfold Avoid at g
  have r := eq_of_subset_of_card_le m (by omega)
  intro x hx
  obtain ⟨l,n⟩ := mem_sdiff.mp hx
  exact (mem_union.mp (show x ∈ u ∪ v by rwa [r])).resolve_right n

theorem Frame.same_lost (h : Frame k F M) (s : #H = k + 2) (a : u ∈ M)
    (b : v ∈ M) (i : u ⊆ H) (j : v ⊆ H) (g : e ∈ H \ u) (f : e ∉ v) : u = v := by
  by_contra ng
  exact f (h.complement s b a (Ne.symm ng) j i g)

theorem Book.promote (x : Book k F M H d u) (h : Frame k F M)
    (l : ∀ b ∈ u, b ≠ d → ∃ v, Partner k F M H d b u v)
    (g : Partner k F M H d b u v) : Book k F M H d v := by
  obtain ⟨a,n,i,_,_,m⟩ := g
  have s := x.out_size h
  refine ⟨a,m.lost.1,i,?_,?_⟩
  · have := card_sdiff_add_card_eq_card i
    rw [h.rep_size a,s] at this
    omega
  intro e he
  have y := h.complement s x.mem a n x.sub i he
  have f : e ≠ d := fun z => (mem_sdiff.mp he).2 (z.symm ▸ m.lost.1)
  obtain ⟨w,a',_,j,q,p',m'⟩ := l e y f
  obtain rfl := h.same_lost s a a' i j he m'.fresh.2
  exact ⟨q,p',m'⟩

theorem Book.companion (x : Book k F M H d u) (h : Frame k F M)
    (l : ∀ b ∈ u, b ≠ d → ∃ v, Partner k F M H d b u v) :
    ∃ v, v ≠ u ∧ Book k F M H d v := by
  have c := card_erase_add_one x.base
  have g := h.rank
  have s := h.rep_size x.mem
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < #(u.erase d))
  obtain ⟨v,j⟩ := l b (mem_erase.mp hb).2 (mem_erase.mp hb).1
  exact ⟨v,j.2.1.symm,x.promote h l j⟩

variable [Nonempty α]

theorem Double.envelope (x : Double k F M u p q) (h : Frame k F M) (a : Book k F M H d u) :
    d = gone u p ∧ H = coverRow u p q := by
  obtain ⟨e,f,n,g⟩ := card_eq_two.mp a.size
  obtain ⟨r,j,m⟩ := a.tip e (by simp [g])
  obtain ⟨s,l,i⟩ := a.tip f (by simp [g])
  have rs : r ≠ s := fun z =>
    n (m.reverse.gone_eq.symm.trans ((congrArg (fun z => gone z u) z).trans i.reverse.gone_eq))
  have o := x.2.2.2.2 _ j
  have y := x.2.2.2.2 _ l
  have r' := m.reverse.gone_eq
  have s' := i.reverse.gone_eq
  have z : H \ u = coverRow u p q \ u := by
    rw [g,x.tips h a.mem]
    rcases o with rfl | rfl <;> rcases y with rfl | rfl
    · exact False.elim (rs rfl)
    · rw [r',s']
    · rw [r',s',pair_comm]
    exact False.elim (rs rfl)
  refine ⟨m.gone_eq.symm.trans (x.slots j),?_⟩
  have b := a.sub
  have c := (x.book h a.mem).sub
  ext i
  have r : i ∈ H \ u ↔ i ∈ coverRow u p q \ u := by rw [z]
  simp only [mem_sdiff] at r
  by_cases e : i ∈ u
  · exact iff_of_true (b e) (c e)
  exact (and_iff_left e).symm.trans (r.trans (and_iff_left e))

theorem Frame.book_unique (h : Frame k F M) (f : u ∈ hard k F M)
    (x : Book k F M H d u) (y : Book k F M R e u) : H = R ∧ d = e := by
  obtain ⟨_,_,p⟩ := h.hard_twin f
  have a := p.envelope h x
  have b := p.envelope h y
  exact ⟨a.2.trans b.2.symm,a.1.trans b.1.symm⟩

end PrivateCover.Full
