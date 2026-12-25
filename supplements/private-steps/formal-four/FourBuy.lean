module

public import FourGraph
import all PrivateDirections

/-! Orient the residual simple graph at unit cost and pay every request. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Four
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 4 F M} {P : Row α → Row α}


def Remaining (Y : Scene 4 F M) (u v : Row α) :=
  RequestEdge Y u v ∧ Tight Y u ∧ Tight Y v

def choices4 (Y : Scene 4 F M) (u : Row α) :=
  (singles 4 F M).filter (Remaining Y u)

theorem choices_degree (Y : Scene 4 F M) (u : Row α) : #(choices4 Y u) ≤ 2 := by
  by_cases a : Tight Y u
  · exact (card_le_card (fun _ x => mem_neighbours.mpr (mem_filter.mp x).2.1 :
      choices4 Y u ⊆ neighbours Y u)).trans a.degree
  have e : choices4 Y u = ∅ := eq_empty_of_forall_notMem fun _ x => a (mem_filter.mp x).2.2.1
  rw [e,card_empty]
  exact Nat.zero_le _

def buy (Y : Scene 4 F M) (O : Row α → Finset (Row α)) (u : Row α) :=
  if Tight Y u then (O u).image (label Y u) else
  if Large Y u then wants Y u else dirs Y u

variable {O : Row α → Finset (Row α)}

theorem small (h : ¬Large Y u) : dirs Y u ⊆ buy Y O u := by
  rw [buy,ite_eq_right (fun e : Tight Y u => h e.1),ite_eq_right h]

theorem direct (e : RequestEdge Y u v) (n : ¬Tight Y u) : label Y u v ∈ buy Y O u := by
  rw [buy,ite_eq_right n]
  split
  · exact e.in_wants
  exact e.in_dirs

theorem budget (m : #(O u) ≤ 1) : #(buy Y O u) ≤ 1 := by
  rw [buy]
  split
  · exact card_image_le.trans m
  next n =>
    split
    next h => exact Nat.le_of_not_gt fun g => n ⟨h,g⟩
    next h => exact Nat.le_of_not_gt h

theorem pay_all (Y : Scene 4 F M) :
    ∃ C, Ask Y C ∧ ∀ u v, Needed Y u v → Y.lost u v ∈ C u ∨ Y.lost v u ∈ C v := by
  obtain ⟨O,l,_,r⟩ := orient (singles 4 F M) (Remaining Y)
    (fun _ _ x => ⟨x.1.swap,x.2.2,x.2.1⟩) 1 id (choices4 Y)
    (fun u _ => choices_degree Y u)
    (fun _ _ _ a _ x => mem_filter.mpr ⟨a,x⟩) (fun _ _ _ _ _ _ _ _ _ _ e => e)
  have f {u v} (e : RequestEdge Y u v) :
      label Y u v ∈ buy Y O u ∨ label Y v u ∈ buy Y O v := by
    by_cases a : Tight Y u
    swap
    · exact .inl (direct e a)
    by_cases b : Tight Y v
    swap
    · exact .inr (direct e.swap b)
    rw [buy,buy,ite_eq_left a,ite_eq_left b]
    exact (r _ e.adj.left _ e.adj.right e.adj.ne ⟨e,a,b⟩).imp
      (fun i => mem_image_of_mem _ i) (fun i => mem_image_of_mem _ i)
  refine ⟨buy Y O,⟨fun _ _ => budget (l _),fun _ _ => small,?_⟩,?_⟩
  · intro u v x
    have e := f (u := u) (v := v) (.inl x)
    rwa [label_A x,label_A x.symm] at e
  intro u v x
  have e := f (u := u) (v := v) (.inr x)
  rwa [label_B x,label_B x.swap] at e

theorem unpaid {C : Row α → Row α} (j : Ask Y C) (h : WideBill Y C A)
    (ht : Target F M t) (miss : ¬ Hits A t) : ∃ P, Pending Y t P ∧ Big Y t P := by
  have clean := h.clean t ht miss
  have no : ¬ ∃ v, Special 4 F M t v := by
    rintro ⟨v,x⟩
    obtain ⟨r'⟩ := x.ticket Y
    exact clean _ r'.single r'.info.A.right (j.small _ r'.single (r'.no_large (by decide))
      (mem_dirs.mpr (.inr (.inr ⟨_,x,rfl⟩))))
  have run : Running 4 F M t := ⟨Y.frame,ht,h.stock t ht miss,no⟩
  have na : ¬ ∃ u v, Request 4 F M t u v true := by
    rintro ⟨u,v,x⟩
    obtain ⟨g,f⟩ := x.formA Y
    obtain ⟨_,m⟩ := x.named Y
    rcases j.edge _ _ g with d | d
    · exact clean _ g.1.left m.left (f.gone_eq.symm ▸ d)
    exact clean _ g.1.right m.right ((x.swap.formA Y).2.gone_eq.symm ▸ d)
  obtain ⟨P,r⟩ := run.choose Y na
  refine ⟨P,r,fun u v c => ?_⟩
  obtain ⟨a,m⟩ := r.named c
  by_contra ng
  exact clean _ a.1.left c.1 (m.gone_eq.symm ▸ j.small _ a.1.left ng a.direction)

theorem cover (Y : Scene 4 F M) : Covered 4 F M := by
  obtain ⟨C,j,h⟩ := pay_all Y
  obtain ⟨A,a⟩ := j.pay
  refine ⟨A,a.faces,a.bound,fun t ht => ?_⟩
  by_cases d : t ∈ M
  · exact a.rep t d
  by_contra ng
  have no := a.clean t ⟨ht,d⟩ ng
  obtain ⟨P,g,b⟩ := unpaid j a ⟨ht,d⟩ ng
  obtain ⟨u,v,c⟩ := g.exists
  let E : Duo Y t P := ⟨u,v,g,c⟩
  rcases h u v ⟨t,P,g,b,c⟩ with i | i
  · exact no u E.adj.1.left E.oi (by change E.bL ∈ C E.left;rw [←E.lostL];exact i)
  exact no v E.adj.1.right E.oj (by change E.bR ∈ C E.right;rw [←E.lostR];exact i)

end PrivateCover.Full.Four
