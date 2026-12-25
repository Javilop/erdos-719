module

public import Special
import all PrivateDirections

/-! After taking isolated choices, an unmarked singleton forces a three-owner target. -/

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

def Isolated (k : ℕ) (F M : Finset (Row α)) (t u p : Row α) :=
  Candidate k F M t u p ∧
  ∀ v, Own k M t v → u ≠ v → ∀ q, Candidate k F M t v q → Avoid k p q

def Supplies (k : ℕ) (F M : Finset (Row α)) (t u : Row α) :=
  (∃ p, Isolated k F M t u p) ∨ ∃ p r, Candidate k F M t u p ∧ Candidate k F M t u r ∧ p ≠ r

def Waiting (k : ℕ) (F M : Finset (Row α)) (t u : Row α) :=
  Own k M t u ∧ ¬Sits k F M u ∧ ¬∃ p, Isolated k F M t u p

def queue (k : ℕ) (F M : Finset (Row α)) (t : Row α) :=
  M.filter (Waiting k F M t)

structure Provision (k : ℕ) (F M : Finset (Row α)) (t : Row α) : Prop where
  singles : ∀ u, Own k M t u → Sits k F M u → ∃ p, Candidate k F M t u p
  rich : ∀ u, Own k M t u → ¬Sits k F M u → Supplies k F M t u

structure Running (k : ℕ) (F M : Finset (Row α)) (t : Row α) : Prop where
  frame : Frame k F M
  target : Target F M t
  buy : Provision k F M t
  none : ¬∃ v, Special k F M t v

omit [Nonempty α] in
theorem mem_queue : u ∈ queue k F M t ↔ Waiting k F M t u :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1.1,h⟩⟩

namespace Running

theorem live (h : Running k F M t) (oi : Waiting k F M t u) : ∃ p, Clear k F M t u p := by
  obtain ⟨p,r,x,y,n⟩ := (h.buy.rich u oi.1 oi.2.1).resolve_left oi.2.2
  exact by_contra fun ng => h.none (h.frame.stuck h.target oi.1 x y n ng)

theorem other (h : Running k F M t) (oi : Waiting k F M t u) (p : Row α) :
    ∃ r, Candidate k F M t u r ∧ r ≠ p := by
  obtain ⟨q,r,x,y,n⟩ := (h.buy.rich u oi.1 oi.2.1).resolve_left oi.2.2
  by_cases e : q = p
  · exact ⟨r,y,e ▸ n.symm⟩
  exact ⟨q,x,e⟩

theorem duel (h : Running k F M t) (oi : Waiting k F M t u)
    (hp : Candidate k F M t u p) :
    ∃ v q o, Duel k F M t u p v q o := by
  by_contra ng
  apply oi.2.2
  refine ⟨p,hp,fun v ov e q hq => not_touch.mp fun g => ?_⟩
  obtain ⟨o,x⟩ := h.frame.duel h.target oi.1 ov e hp hq g
  exact ng ⟨v,q,o,x⟩

theorem short (h : Running k F M t) (oi : Waiting k F M t u)
    (x : Clear k F M t u p) (only : ∀ q, Clear k F M t u q → q = p)
    (ng : ¬∃ a ∈ wordOf k M t u p, Mark k F M t u a) :
    ∃ v w, Sits k F M v ∧ ¬Sits k F M w ∧ u ≠ w ∧ w ≠ v ∧
      Scope k F M {u,v,w} t := by
  obtain ⟨r,g,n⟩ := h.other oi p
  obtain ⟨v,q,o,a,b⟩ := h.frame.block_duel h.target oi.1 g (fun c => n (only r c))
  obtain ⟨w,s,_,y⟩ := h.duel oi x.1
  have e := a.different y n b
  refine ⟨v,w,b,fun t' => x.2 ⟨_,_,y.block t'⟩,y.ne,e.symm,a.three y e n ?_ b⟩
  intro z hz
  by_cases l : z = r
  · exact .inl l
  right
  by_contra f
  obtain ⟨_,_,_,z',s'⟩ := h.frame.block_duel h.target oi.1 hz (fun c => f (only z c))
  exact ng (a.marker z' (Ne.symm l) b s' x.1)

theorem unique_hit (h : Running k F M t) (oi : Waiting k F M t u)
    (oj : Waiting k F M t v) (ne : u ≠ v)
    (hp : Clear k F M t u p) (hq : Clear k F M t v q)
    (x : ∀ r, Clear k F M t u r → r = p) (y : ∀ s, Clear k F M t v s → s = q)
    (a : Sits k F M w) (g : Scope k F M {u,w,v} t) : Avoid k p q := by
  obtain ⟨r,i,ri⟩ := h.other oi p
  obtain ⟨s,j,sj⟩ := h.other oj q
  obtain ⟨z,e,_,dx,b⟩ := h.frame.block_duel h.target oi.1 i (fun c => ri (x _ c))
  obtain ⟨l,d,_,dy,c⟩ := h.frame.block_duel h.target oj.1 j (fun f => sj (y _ f))
  have same (r : Row α) (o : Own k M t r) (s : Sits k F M r) : r = w := by
    have e' := g.2 _ o.1 o.2
    simp only [mem_insert,mem_singleton] at e'
    rcases e' with rfl | rfl | rfl
    · exact False.elim (oi.2.1 s)
    · rfl
    exact False.elim (oj.2.1 s)
  obtain rfl := same z dx.right b
  obtain rfl := same l dy.right c
  obtain rfl := a.unique dx.second.1 dy.second.1
  exact not_touch.mp fun j' => Code.survive
    ((h.frame.coded h.target oi.1 dx.right dx.ne i dx.second).mp dx.touch)
    ((h.frame.coded h.target oj.1 dy.right dy.ne j dy.second).mp dy.touch)
    (h.frame.good h.target dx.right dx.second)
    (h.frame.line oi.1.1 i.1 hp.1.1 t) (h.frame.line oj.1.1 j.1 hq.1.1 t)
    (h.frame.good h.target oi.1 hp.1) (h.frame.good h.target oj.1 hq.1)
    (fun z => ri (h.frame.code_inj h.target oi.1 i hp.1 z))
    (fun z => sj (h.frame.code_inj h.target oj.1 j hq.1 z))
    ((h.frame.coded h.target oi.1 oj.1 ne hp.1 hq.1).mp j')

end Running

end PrivateCover.Full
