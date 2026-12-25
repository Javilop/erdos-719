module

public import Recipients
import all PrivateDirections

/-! Choose one donor per envelope, prioritizing books which need no donor. Charge a donor only once across all envelopes. -/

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

structure Pool (k : ℕ) (F M D : Finset (Row α)) : Prop where
  sub : D ⊆ rich k F M
  cost : #D ≤ #(hard k F M \ D)
  pay : ∀ u ∈ hard k F M \ D, ∃ v ∈ D, Donates k F M v u

theorem choose_lead (k : ℕ) (F M : Finset (Row α)) (H : Row α) (d : α) :
    ∃ v, (∀ u, Book k F M H d u → Book k F M H d v) ∧
      (∀ u, Book k F M H d u → u ∉ hard k F M → v ∉ hard k F M) := by
  by_cases e : ∃ v, Book k F M H d v ∧ v ∉ hard k F M
  · obtain ⟨v,x,y⟩ := e
    exact ⟨v,fun _ _ => x,fun _ _ _ => y⟩
  have g : ∀ u, Book k F M H d u → u ∉ hard k F M → False :=
    fun u b n => e ⟨u,b,n⟩
  by_cases f : ∃ v, Book k F M H d v
  · obtain ⟨v,x⟩ := f
    exact ⟨v,fun _ _ => x,fun u y b => False.elim (g u y b)⟩
  exact ⟨∅,fun _ y => False.elim (f ⟨_,y⟩),fun _ y _ => False.elim (f ⟨_,y⟩)⟩

theorem Frame.pool (h : Frame k F M) : ∃ D, Pool k F M D := by
  choose L g j using choose_lead k F M
  let D := (rich k F M).filter fun v =>
    ∃ u ∈ hard k F M, ∃ H d, Book k F M H d u ∧ v = L H d
  have member {u H d} (a : u ∈ hard k F M) (b : Book k F M H d u) : L H d ∈ D :=
    mem_filter.mpr ⟨(g H d _ b).rich,u,a,H,d,b,rfl⟩
  have forced {u H d} (a : u ∈ hard k F M) (b : Book k F M H d u) (l : u ∈ D) :
      u = L H d := by
    obtain ⟨_,_,_,R,e,y,k'⟩ := mem_filter.mp l
    have z := g R e _ y
    rw [← k'] at z
    obtain ⟨rfl,rfl⟩ := h.book_unique a b z
    exact k'
  have assign (v) : ∃ u, v ∈ D → u ∈ hard k F M \ D ∧
      ∃ H d, Book k F M H d u ∧ v = L H d := by
    by_cases x : v ∈ D
    · obtain ⟨_,u,f,H,d,y,l⟩ := mem_filter.mp x
      by_cases a : u = v
      · subst u
        obtain ⟨R,e,z,w,n,m⟩ := h.hard_books f
        obtain ⟨rfl,rfl⟩ := h.book_unique f y z
        have b : w ∈ hard k F M := by_contra fun ng => j H d _ m ng (l ▸ f)
        exact ⟨w,fun _ => ⟨mem_sdiff.mpr ⟨b,fun c => n ((forced b m c).trans l.symm)⟩,
          H,d,m,l⟩⟩
      exact ⟨u,fun _ => ⟨mem_sdiff.mpr ⟨f,fun c => a ((forced f y c).trans l.symm)⟩,
        H,d,y,l⟩⟩
    exact ⟨∅,fun e => False.elim (x e)⟩
  choose S z using assign
  refine ⟨D,filter_subset _ _,card_le_card_of_injOn S (fun _ x => (z _ x).1) ?_,?_⟩
  · intro v hv w hw e
    obtain ⟨H,d,y,l⟩ := (z _ hv).2
    obtain ⟨R,c,i,m⟩ := (z _ hw).2
    rw [← e] at i
    obtain ⟨rfl,rfl⟩ := h.book_unique (mem_sdiff.mp (z _ hv).1).1 y i
    exact l.trans m.symm
  intro u hu
  obtain ⟨a,b⟩ := mem_sdiff.mp hu
  obtain ⟨H,d,y,_⟩ := h.hard_books a
  exact ⟨_,member a y,fun e => b (e ▸ member a y),H,d,y,g H d _ y⟩

end PrivateCover.Full
