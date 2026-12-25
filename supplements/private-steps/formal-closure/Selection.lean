module

public import Waiting
import all PrivateDirections

/-! Unrestricted-rank selection. Every supplied target yields an actual single conflict or a special request. -/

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

namespace Running

theorem small (h : Running k F M t) (oi : Waiting k F M t u)
    (x : Clear k F M t u p) (only : ∀ q, Clear k F M t u q → q = p)
    (ng : ¬∃ a ∈ wordOf k M t u p, Mark k F M t u a) :
    Plan k F M t (queue k F M t) := by
  obtain ⟨v,w,b,_,uw,_,d⟩ := h.short oi x only ng
  have third {i} (wi : Waiting k F M t i) (e : i ≠ u) : i = w := by
    have g := d.2 _ wi.1.1 wi.1.2
    simp only [mem_insert,mem_singleton] at g
    exact (g.resolve_left e).resolve_left (fun f => wi.2.1 (f.symm ▸ b))
  have get (i) : ∃ q, Waiting k F M t i → Clear k F M t i q ∧ (i ≠ u → Avoid k p q) := by
    by_cases wi : Waiting k F M t i
    · by_cases e : i = u
      · subst i
        exact ⟨p,fun _ => ⟨x,fun c => False.elim (c rfl)⟩⟩
      obtain rfl := third wi e
      obtain ⟨q,y⟩ := h.live wi
      by_cases g : Touch k p q
      · have neq : ¬∀ s, Clear k F M t i s → s = q :=
          fun a => disjoint_tests g (h.unique_hit oi wi uw x y only a b d)
        have ex : ∃ s, Clear k F M t i s ∧ s ≠ q := by
          exact by_contra fun ng => neq fun s hs => by_contra fun l => ng ⟨s,hs,l⟩
        obtain ⟨s,w',a⟩ := ex
        exact ⟨s,fun _ => ⟨w',fun _ => not_touch.mp fun ps =>
          a (h.frame.per_opponent h.target wi.1 oi.1 e w'.1 y.1 x.1 (rev ps) (rev g))⟩⟩
      exact ⟨q,fun _ => ⟨y,fun _ => not_touch.mp g⟩⟩
    exact ⟨∅,fun z => False.elim (wi z)⟩
  choose P f using get
  refine ⟨P,fun _ i => (f _ (mem_queue.mp i)).1,?_⟩
  intro i hi j hj ne
  have a := mem_queue.mp hi
  have c := mem_queue.mp hj
  by_cases e : i = u
  · rw [e,only _ (f _ oi).1]
    exact (f _ c).2 (e ▸ ne.symm)
  have f' : j = u := by_contra fun l => ne ((third a e).trans (third c l).symm)
  rw [f',only _ (f _ oi).1]
  exact flip ((f _ a).2 e)

theorem plan (h : Running k F M t) : Plan k F M t (queue k F M t) := by
  by_contra ng
  apply ng
  apply h.frame.admit_lists h.target
  refine ⟨fun _ a => (mem_queue.mp a).1,fun _ a => (mem_queue.mp a).2.1,
    fun _ a => h.live (mem_queue.mp a),?_⟩
  exact fun _ a _ x c => by_contra fun n => ng (h.small (mem_queue.mp a) x c n)

def Approved (k : ℕ) (F M : Finset (Row α)) (t : Row α) (P : Row α → Row α)
    (u p : Row α) := Candidate k F M t u p ∧ (¬Sits k F M u →
      Isolated k F M t u p ∨ (Waiting k F M t u ∧ p = P u ∧ Clear k F M t u p))

theorem options (h : Running k F M t) {P : Row α → Row α}
    (j : ∀ u ∈ queue k F M t, Clear k F M t u (P u)) (u : Row α) :
    ∃ p, Own k M t u → Approved k F M t P u p := by
  by_cases oi : Own k M t u
  · by_cases b : Sits k F M u
    · obtain ⟨p,c⟩ := h.buy.singles u oi b
      exact ⟨p,fun _ => ⟨c,fun e => False.elim (e b)⟩⟩
    by_cases g : ∃ p, Isolated k F M t u p
    · obtain ⟨p,c⟩ := g
      exact ⟨p,fun _ => ⟨c.1,fun _ => .inl c⟩⟩
    have w : Waiting k F M t u := ⟨oi,b,g⟩
    have c := j _ (mem_queue.mpr w)
    exact ⟨P u,fun _ => ⟨c.1,fun _ => .inr ⟨w,rfl,c⟩⟩⟩
  exact ⟨∅,fun x => False.elim (oi x)⟩

omit [Nonempty α] in
theorem approved_single {P : Row α → Row α}
    (j : ∀ u ∈ queue k F M t, ∀ v ∈ queue k F M t, u ≠ v → Avoid k (P u) (P v))
    (oi : Own k M t u) (oj : Own k M t v) (ne : u ≠ v)
    (x : Approved k F M t P u p) (y : Approved k F M t P v q)
    (e : Touch k p q) : Sits k F M u := by
  by_contra b
  rcases x.2 b with g | ⟨r,rfl,c⟩
  · exact disjoint_tests e (g.2 _ oj ne _ y.1)
  have f : ¬ Sits k F M v := fun f => c.2 ⟨_,_,oj,ne,f,y.1,e⟩
  rcases y.2 f with g | ⟨s,rfl,_⟩
  · exact disjoint_tests (rev e) (g.2 _ oi ne.symm _ x.1)
  exact disjoint_tests e (j _ (mem_queue.mpr r) _ (mem_queue.mpr s) ne)

end Running

def Request (k : ℕ) (F M : Finset (Row α)) (t u v : Row α) (o : Bool) :=
  ∃ p q, Duel k F M t u p v q o ∧ Sits k F M u ∧ Sits k F M v

theorem Frame.selection (h : Frame k F M) (ht : Target F M t)
    (b : Provision k F M t) :
    (∃ v, Special k F M t v) ∨ ∃ u v o, Request k F M t u v o := by
  by_cases g : ∃ v, Special k F M t v
  · exact .inl g
  have i : Running k F M t := ⟨h,ht,b,g⟩
  obtain ⟨P,j,l⟩ := i.plan
  choose f hf using i.options j
  obtain ⟨u,v,x,y,n,e⟩ := h.conflict ht (P := f) fun u z => (hf u z).1
  obtain ⟨o,d⟩ := h.duel ht x y n (hf _ x).1 (hf _ y).1 e
  exact .inr ⟨_,_,_,_,_,d,Running.approved_single l x y n (hf _ x) (hf _ y) e,
    Running.approved_single l y x n.symm (hf _ y) (hf _ x) (rev e)⟩

end PrivateCover.Full
