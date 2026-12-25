module

public import Pure
import all PrivateDirections

/-! A residual row has a simultaneous choice whose only clashes are paired single B requests. -/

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

variable {Y : Scene k F M}

variable {P C : Row α → Row α}

def Clash (k : ℕ) (M : Finset (Row α)) (t : Row α) (P : Row α → Row α) (u v : Row α) :=
  Own k M t u ∧ Own k M t v ∧ u ≠ v ∧ Touch k (P u) (P v)

structure Pending (Y : Scene k F M) (t : Row α) (P : Row α → Row α) : Prop where
  target : Target F M t
  picks : ∀ u, Own k M t u → Candidate k F M t u (P u)
  kind : ∀ u v, Clash k M t P u v → Request k F M t u v false

theorem Running.choose (i : Running k F M t) (Y : Scene k F M)
    (no : ¬∃ u v, Request k F M t u v true) : ∃ P, Pending Y t P := by
  obtain ⟨p,j,l⟩ := i.plan
  choose f hf using i.options j
  refine ⟨f,i.target,fun u y => (hf u y).1,?_⟩
  rintro u v ⟨x,y,n,e⟩
  obtain ⟨o,d⟩ := i.frame.duel i.target x y n (hf _ x).1 (hf _ y).1 e
  have g : Request k F M t u v o :=
    ⟨_,_,d,approved_single l x y n (hf _ x) (hf _ y) e,
      approved_single l y x n.symm (hf _ y) (hf _ x) (rev e)⟩
  cases o
  · exact g
  exact False.elim (no ⟨_,_,g⟩)

omit [Nonempty α] in
theorem Clash.swap (x : Clash k M t P u v) : Clash k M t P v u :=
  ⟨x.2.1,x.1,x.2.2.1.symm,rev x.2.2.2⟩

theorem Pending.exists (g : Pending Y t P) : ∃ u v, Clash k M t P u v :=
  Y.frame.conflict g.target g.picks

theorem Pending.chosen (g : Pending Y t P) (x : Own k M t u) (a : u ∈ singles k F M) :
    P u = Y.P u :=
  (Y.good _ a).2 _ (g.picks _ x).1

theorem Pending.named (g : Pending Y t P) (x : Clash k M t P u v) :
    TypeB Y u v ∧ Move u t (Y.lost u v) (Y.drop v) :=
  (g.kind _ _ x).formB Y

theorem Pending.pair (g : Pending Y t P) (x : Clash k M t P u v) :
    Duel k F M t u (Y.P u) v (Y.P v) false :=
  ((g.kind _ _ x).named Y).2

theorem Pending.unique (g : Pending Y t P) (x : Clash k M t P u v)
    (z : Clash k M t P u w) : v = w :=
  Y.frame.holes g.target x.2.1 z.2.1 ((g.pair x).swap.1.symm.trans (g.pair z).swap.1)

theorem Pending.meets (g : Pending Y t P) (x : Own k M t u)
    (y : Own k M t v) (e : u ≠ v) (a : TypeB Y u v) : Clash k M t P u v := by
  refine ⟨x,y,e,?_⟩
  rw [g.chosen x a.1.left,g.chosen y a.1.right]
  exact a.1.touch

def Wide (Y : Scene k F M) (t : Row α) (P : Row α → Row α) :=
  ∀ u v, Clash k M t P u v → HighB Y u

def Width (Y : Scene k F M) :=
  ∀ t P, Pending Y t P → Wide Y t P → False

end PrivateCover.Full
