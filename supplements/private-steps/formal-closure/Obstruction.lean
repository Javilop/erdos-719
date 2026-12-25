module

public import Branch
import all PrivateDirections

/-! Checking a proposed augmentation inside the represented positions. -/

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

def apart : List ℕ → Bool
  | [] => true
  | i :: l => (l.all fun j => !near i j) && apart l

def jumps (T : Board) (L W : List ℕ) :=
  decide (T.cards.length < W.length) && (W.all fun i => decide (i ∈ L)) && apart W

theorem space_cons (X : Chart α) (i : ℕ) (W : List ℕ) :
    space X (i :: W) = insert (X.val i) (space X W) := by
  simp [space]

theorem separated (h : Frame k F M) (l : Pool k F M X T W) (p : apart W = true) :
    #(space X W) = W.length ∧ Packing k (space X W) := by
  induction W with
  | nil => simp [space,Packing]
  | cons i W ih =>
    have x := l i List.mem_cons_self
    have r : Pool k F M X T W := fun j e => l j (List.mem_cons_of_mem _ e)
    rw [apart,Bool.and_eq_true] at p
    have f (v) (a : v ∈ space X W) : Avoid k (X.val i) v := by
      obtain ⟨j,e,rfl⟩ := mem_space.mp a
      exact (x.1.avoid (x.size h) j).mp (Bool.not_eq_true' _ |>.mp
        (List.all_eq_true.mp p.1 _ e))
    have no : X.val i ∉ space X W := fun a => avoids_ne (x.size h) (f _ a) rfl
    obtain ⟨c,d⟩ := ih r p.2
    rw [space_cons,card_insert_of_notMem no,c,List.length_cons]
    refine ⟨rfl,fun u hu v hv e => ?_⟩
    rcases mem_insert.mp hu with rfl | b <;> rcases mem_insert.mp hv with rfl | g
    · exact False.elim (e rfl)
    · exact f _ g
    · exact flip (f _ b)
    exact d _ b _ g e

theorem Base.no_jump (h : Base k F M X T) (l : Pool k F M X T L)
    (j : jumps T L W = true) : False := by
  simp only [jumps,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at j
  obtain ⟨⟨a,b⟩,s⟩ := j
  have p : Pool k F M X T W := fun i e => l i (b i e)
  obtain ⟨c,g⟩ := separated h.frame p s
  have sub : space X W ⊆ remaining k F (M \ space X T.positions) := by
    intro v hv
    obtain ⟨i,e,rfl⟩ := mem_space.mp hv
    exact scope_iff.mp (p i e).2
  have m := maximum_remaining h.frame.size h.frame.sub h.frame.pk h.frame.mx h.sub _ sub g
  have n : #(space X T.positions) ≤ T.cards.length := by
    unfold space Board.positions
    exact (List.toFinset_card_le _).trans (by simp)
  omega

end PrivateCover.Full.Finite
