module

public import PositionPool

/-! A pending row has survived the initial single payments and blocks no paired position. Compatibility allows either a common face or opposite contacts on some pair. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

variable {assign : Row α → Part α}

def Pending (F : Family α) (S P : Parts α) (t : Row α) :=
  t ∈ F ∧ ¬Hits (pre S) t ∧ ¬Blocked P t

def Opposite (P : Parts α) (t u : Row α) :=
  ∃ g ∈ P, ∃ x ∈ g.2, ∃ y ∈ g.2, x ≠ y ∧ Touch t (side g x) ∧ Touch u (side g y)

def Compatible (P : Parts α) (t u : Row α) := Touch t u ∨ Opposite P t u

structure Assignment (F : Family α) (S P : Parts α) (R : Family α)
    (assign : Row α → Part α) : Prop where
  owner : ∀ t, Pending F S P t → t ∉ R → assign t ∈ S ∧ Touch t (Full.owner (assign t))
  agree : ∀ t u, Pending F S P t → t ∉ R → Pending F S P u → u ∉ R →
    assign t = assign u → Compatible P t u

structure Tip (F : Family α) (S P : Parts α) (i : Part α) (x a : α) : Prop where
  dir : x ∈ i.2
  fresh : a ∉ owner i
  row : Pending F S P (spot i x a)

theorem Pending.locate (h : Pending F S P t) (o : Product F S P) (m : i ∈ S)
    (q : Touch t (owner i)) : ∃ x a, Tip F S P i x a ∧ t = spot i x a := by
  obtain ⟨x,l,a,v,rfl⟩ :=
    (near_of_miss o m q h.2.1).locate (o.single _ m) (o.size _ h.1)
  exact ⟨_,_,⟨l,v,h⟩,rfl⟩

theorem single_restriction (o : Product F S P) (m : i ∈ S) : Product F {i} P := by
  refine ⟨o.size,?_,o.pair,?_,?_,o.pp,?_⟩
  · intro j h
    rw [mem_singleton.mp h]
    exact o.single _ m
  · simp
  · intro j h
    rw [mem_singleton.mp h]
    exact o.sp _ m
  simp

theorem Tip.single (h : Tip F S P i x a) : AtTip F {i} P i x a :=
  ⟨h.dir,h.fresh,h.row.1,by simp,h.row.2.2⟩

theorem Pending.solo (h : Pending F S P t) (o : Product F S P) (m : i ∈ S)
    (q : Touch t (owner i)) (d : ¬Exceptional S P t) : Local F S P i t := by
  refine ⟨h.1,?_,h.2.2⟩
  intro j l n
  apply not_touch.mp
  intro r
  exact d ⟨⟨i,m,j,l,double_contact o m l n.symm h.1
    (near_of_miss o m q h.2.1) (near_of_miss o l r h.2.1)⟩,h.2.2⟩

theorem avoids_second (_o : Product F S P) (h : Pending F S P t) (m : g ∈ P)
    (e : g.2 = {x,y}) (q : Touch t (side g x)) : Avoid t (side g y) := by
  apply not_touch.mp
  intro b
  apply h.2.2
  refine ⟨g,m,?_⟩
  intro z l
  rw [e,mem_insert,mem_singleton] at l
  rcases l with rfl | rfl
  · exact q
  exact b

theorem Opposite.clash (h : Opposite P t u) (o : Product F S P) (l : Pending F S P t)
    (r : Pending F S P u) : ∃ g ∈ P, ∃ x y, Clash g t u x y := by
  obtain ⟨g,m,x,b,y,d,n,a,c⟩ := h
  have e := near_two b d n (o.pair _ m).ends
  exact ⟨_,m,x,y,e,n,a,c,avoids_second o l m e a,avoids_second o r m (e.trans (pair_comm _ _)) c⟩

end Representatives.Positions
