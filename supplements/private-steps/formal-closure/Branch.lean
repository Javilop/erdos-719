module

public import BoardMoves
import all PrivateDirections

/-! Branching on forced gains is exhaustive. The newly private row need not be an original option. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Finite
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g : α} {i j l m n o : ℕ}

variable {X : Chart α}

variable {T : Board} {C E G : Card} {L W V : List ℕ}

structure Action where
  x : ℕ
  p : ℕ
  y : ℕ
  q : ℕ
  z : ℕ
  first : Bool

def Board.get (T : Board) (i : ℕ) := T.cards.getD i default

def Action.ok (a : Action) (T : Board) (L : List ℕ) :=
  let x := T.get a.x
  let y := T.get a.y
  let z := T.get a.z
  triangle T x y z && steps T L x y z a.p a.q

def options (T : Board) (x y z : Card) (p q : ℕ) (b : Bool) :=
  let f := if b then checkGain T x y z p q z.id else checkGain T x y z z.id q p
  (candidates x y z).filter f

def Action.possible (a : Action) (T : Board) :=
  options T (T.get a.x) (T.get a.y) (T.get a.z) a.p a.q a.first

theorem Three.branches (r : Three k F M X T C E G) (h : Base k F M X T)
    (l : Pool k F M X T L) (g : steps T L C E G i j = true) (b : Bool) :
    ∃ n ∈ options T C E G i j b, Known k F M X T.positions n := by
  obtain ⟨p,_,a,w⟩ := r.final h l g
  have z := h.rows _ r.zmem
  simp only [steps,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at g
  obtain ⟨⟨⟨_,q⟩,⟨⟨_,zq⟩,pq⟩⟩,_⟩ := g
  have f := l _ q
  have qz := avoids_ne (f.size h.frame) ((f.1.avoid (f.size h.frame) _).mp zq)
  have qp := avoids_ne (f.size h.frame) ((f.1.avoid (f.size h.frame) _).mp pq)
  have zp := private_ne_any z.mem a
  cases b
  · rw [pair_comm (X.val i),insert_comm] at w
    obtain ⟨n,d,e,c⟩ := r.gain h z.legal qz zp.symm w
    exact ⟨n,List.mem_filter.mpr ⟨d,c⟩,e⟩
  rw [insert_comm] at w
  obtain ⟨n,d,e,c⟩ := r.gain h p qp zp w
  exact ⟨n,List.mem_filter.mpr ⟨d,c⟩,e⟩

theorem Action.branches (a : Action) (h : Base k F M X T) (l : Pool k F M X T L)
    (g : a.ok T L = true) :
    ∃ n ∈ a.possible T, Pool k F M X T (n :: L) := by
  obtain ⟨t,s⟩ := Bool.and_eq_true _ _ |>.mp g
  obtain ⟨n,d,e⟩ := (h.triangle t).branches h l s a.first
  refine ⟨n,d,fun i hi => ?_⟩
  rcases List.mem_cons.mp hi with rfl | m
  · exact e
  exact l i m

end PrivateCover.Full.Finite
