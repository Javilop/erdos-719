module

public import Obstruction
import all PrivateDirections

/-! A small proof language of gains and augmentations. Its only inputs beyond the diagram are explicit proof trees. -/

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

inductive Tree
  | rows
  | pack (w : List ℕ)
  | split (a : Action) (children : List (ℕ × Tree))

def reached (goal : List (List ℕ)) (L : List ℕ) :=
  goal.any fun l => l.all fun i => decide (i ∈ L)

def test (T : Board) (goal : List (List ℕ)) : ℕ → List ℕ → Tree → Bool
  | 0, _, _ => false
  | _ + 1, L, .rows => reached goal L
  | _ + 1, L, .pack W => jumps T L W
  | n + 1, L, .split a children =>
      a.ok T L && (a.possible T).all fun i =>
        children.any fun pair => pair.1 == i && test T goal n (i :: L) pair.2

def Outcome (k : ℕ) (F M : Finset (Row α)) (X : Chart α) (T : Board) (goal : List (List ℕ)) :=
  ∃ l ∈ goal, Pool k F M X T l

def verify (T : Board) (goal : List (List ℕ)) (c : Tree) :=
  supported T && (!admissible T || test T goal 16 T.initial c)

variable {goal : List (List ℕ)} {z' : Tree}

theorem run_sound (h : Base k F M X T) (l : Pool k F M X T L)
    (g : test T goal n L z' = true) : Outcome k F M X T goal := by
  induction n generalizing L z' with
  | zero => simp [test] at g
  | succ n ih =>
    cases z' with
    | rows =>
      simp only [test,reached,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at g
      obtain ⟨w,a,b⟩ := g
      exact ⟨w,a,fun i e => l i (b i e)⟩
    | pack w =>
      rw [test] at g
      exact False.elim (h.no_jump l g)
    | split a ch =>
      rw [test,Bool.and_eq_true] at g
      obtain ⟨i,e,p⟩ := a.branches h l g.1
      obtain ⟨c,_,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp g.2 _ e)
      exact ih p (Bool.and_eq_true _ _ |>.mp b).2

theorem Base.sound (h : Base k F M X T) (g : verify T goal z' = true) :
    Outcome k F M X T goal := by
  rw [verify,Bool.and_eq_true] at g
  have x := h.admissible g.1
  have y := g.2
  rw [x,Bool.not_true,Bool.false_or] at y
  exact run_sound h (h.initial (support_check g.1)) y

theorem Base.refute (h : Base k F M X T) (g : verify T [] z' = true) : False := by
  obtain ⟨_,e,_⟩ := h.sound g
  exact List.not_mem_nil e

theorem Base.force (h : Base k F M X T) (g : verify T [L] z' = true) :
    Pool k F M X T L := by
  obtain ⟨_,e,p⟩ := h.sound g
  rwa [List.mem_singleton.mp e] at p

end PrivateCover.Full.Finite
