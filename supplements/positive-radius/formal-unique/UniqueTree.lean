module

public import UniqueBoard
import all PrivateDirections

/-! A small proof language. A step enumerates the second completion of a partial packing. Three distinct completions and augmentations terminate a branch. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

open _root_.PrivateCover.Full.Finite

variable {X : Chart α} {T : Board} {L W V : List ℕ} {a₁ a₂ m₁ m₂ b₁ j₁ j₂ : ℕ}


def validChoices (T : Board) (W : List ℕ) (i : ℕ) :=
  (dictionary T).filter fun j => j != i && W.all fun a => !near j a

def tooMany (T : Board) (L W : List ℕ) (a b c : ℕ) :=
  ready T L W a && ready T L W b && ready T L W c && b != a && c != a && b != c

theorem overfull (o : Opt F M) (h : Base 4 F M X T) (l : Finite.Pool 4 F M X T L)
    (r : tooMany T L W a₁ a₂ b₁ = true) : False := by
  simp only [tooMany,Bool.and_eq_true,bne_iff_ne] at r
  obtain ⟨⟨⟨⟨⟨x,y⟩,z⟩,d⟩,f⟩,g⟩ := r
  obtain ⟨p,_,_,e⟩ := extensions o h l x
  have i := (ready_pool l x a₁ List.mem_cons_self).1
  have j := (ready_pool l y a₂ List.mem_cons_self).1
  have k := (ready_pool l z b₁ List.mem_cons_self).1
  have r₁ := e _ (mt (j.inj i).mp d) (ready_extends h l y)
  have r₂ := e _ (mt (k.inj i).mp f) (ready_extends h l z)
  exact g ((j.inj k).mp (r₁.trans r₂.symm))

theorem second_choice (o : Opt F M) (h : Base 4 F M X T) (l : Finite.Pool 4 F M X T L)
    (r : ready T L W a₁ = true) :
    ∃ i ∈ validChoices T W a₁, Finite.Pool 4 F M X T (i :: L) := by
  obtain ⟨p,n,a,_⟩ := extensions o h l r
  obtain ⟨i,e,f⟩ := in_dictionary o h a.1
  have s := scope_iff.mpr (show p ∈ remaining 4 F (M \ space X T.positions) from a.1)
  have g : Known 4 F M X T.positions i := ⟨f.1,f.2.symm ▸ s⟩
  refine ⟨i,?_,fun _ y => (List.mem_cons.mp y).elim (fun z => z.symm ▸ g) (l _)⟩
  rw [validChoices,List.mem_filter,Bool.and_eq_true,bne_iff_ne,List.all_eq_true]
  refine ⟨e,fun x => n (f.2.symm.trans (congrArg X.val x)),fun j z => ?_⟩
  rw [Bool.not_eq_true',g.1.avoid (g.size h.frame),f.2]
  exact a.2 _ (in_space z)

inductive Cert
  | goal
  | jump (w : List ℕ)
  | over (w : List ℕ) (a b c : ℕ)
  | step (w : List ℕ) (a : ℕ) (children : List (ℕ × Cert))

def checkStep (T : Board) (goal : List (List ℕ)) : ℕ → List ℕ → Cert → Bool
  | 0, _, _ => false
  | _ + 1, L, .goal => reached goal L
  | _ + 1, L, .jump W => jumps T L W
  | _ + 1, L, .over W a b c => tooMany T L W a b c
  | n + 1, L, .step W a ch =>
      ready T L W a && (validChoices T W a).all fun i =>
        ch.any fun pair => pair.1 == i && checkStep T goal n (i :: L) pair.2

def check (T : Board) (goal : List (List ℕ)) (z : Cert) :=
  supported T && (!admissible T || checkStep T goal 16 T.initial z)

variable {goal : List (List ℕ)} {z' : Cert} {depth : ℕ}

theorem steps_sound (o : Opt F M) (h : Base 4 F M X T) (l : Finite.Pool 4 F M X T L)
    (g : checkStep T goal depth L z' = true) : Outcome 4 F M X T goal := by
  induction depth generalizing L z' with
  | zero => simp [checkStep] at g
  | succ n ih =>
    cases z' with
    | goal =>
      simp only [checkStep,reached,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at g
      obtain ⟨w,a,b⟩ := g
      exact ⟨w,a,fun i e => l i (b i e)⟩
    | jump w =>
      rw [checkStep] at g
      exact False.elim (h.no_jump l g)
    | over w a b c =>
      rw [checkStep] at g
      exact False.elim (overfull o h l g)
    | step w a ch =>
      rw [checkStep,Bool.and_eq_true] at g
      obtain ⟨i,e,p⟩ := second_choice o h l g.1
      obtain ⟨c,_,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp g.2 _ e)
      exact ih p (Bool.and_eq_true _ _ |>.mp b).2

theorem sound (o : Opt F M) (h : Base 4 F M X T) (g : check T goal z' = true) :
    Outcome 4 F M X T goal := by
  rw [check,Bool.and_eq_true] at g
  have x := h.admissible g.1
  have y := g.2
  rw [x,Bool.not_true,Bool.false_or] at y
  exact steps_sound o h (h.initial (support_check g.1)) y

variable {Y Z : List ℕ} {a' b' c' d' : ℕ}

def runBatch (f : List ℕ → List ℕ → Cert → Bool) :
    List (List ℕ × List ℕ) → List Cert → Bool
  | [], [] => true
  | (a,b) :: l, t :: ts => f a b t && runBatch f l ts
  | _, _ => false

theorem runBatch_ok {f : List ℕ → List ℕ → Cert → Bool}
    {L : List (List ℕ × List ℕ)} {ts : List Cert}
    (j : runBatch f L ts = true) (b : (Y,Z) ∈ L) : ∃ t, f Y Z t = true := by
  induction L generalizing ts with
  | nil => exact False.elim (List.not_mem_nil b)
  | cons p l ih =>
    cases ts with
    | nil => simp [runBatch] at j
    | cons t ts =>
      obtain ⟨w,z⟩ := p
      rw [runBatch,Bool.and_eq_true] at j
      rcases List.mem_cons.mp b with e | e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨t,j.1⟩
      exact ih j.2 e

theorem runZoom {f : List ℕ → List ℕ → Cert → Bool} {ts : List Cert}
    (b : runBatch f (zoom a' b' c' d') ts = true) (x : Y ∈ inside a' b' c') (y : Z ∈ Finite.outside a' b' c' d') :
    ∃ t, f Y Z t = true :=
  runBatch_ok b (List.mem_flatMap.mpr ⟨_,x,List.mem_map.mpr ⟨_,y,rfl⟩⟩)

end PrivateCover.Full.Unique
