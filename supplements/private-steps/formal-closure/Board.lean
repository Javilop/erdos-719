module

public import ChartMove
import all PrivateDirections

/-! A finite diagram specifies complete private lists at some representatives and any additional rows with their allowed supports. -/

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

structure Card where
  id : ℕ
  priv : List ℕ
  deriving DecidableEq, Inhabited

structure Extra where
  id : ℕ
  allowed : List ℕ
  deriving DecidableEq

structure Board where
  cards : List Card
  additional : List Extra := []

def Board.positions (T : Board) := T.cards.map Card.id
def Board.initial (T : Board) :=
  T.cards.flatMap (fun x => x.id :: x.priv) ++ T.additional.map Extra.id

def space (X : Chart α) (W : List ℕ) := (W.map X.val).toFinset

def Known (k : ℕ) (F M : Finset (Row α)) (X : Chart α) (W : List ℕ) (i : ℕ) :=
  Legal X i ∧ Scope k F M (space X W) (X.val i)

structure Correct (k : ℕ) (F M : Finset (Row α)) (X : Chart α) (c : Card) : Prop where
  legal : Legal X c.id
  mem : X.val c.id ∈ M
  options : ∀ i ∈ c.priv, Legal X i ∧ Private k F M (X.val c.id) (X.val i)
  full : ∀ p, Private k F M (X.val c.id) p → ∃ i ∈ c.priv, X.val i = p

structure Base (k : ℕ) (F M : Finset (Row α)) (X : Chart α) (T : Board) : Prop where
  frame : Frame k F M
  rows : ∀ c ∈ T.cards, Correct k F M X c
  extra : ∀ e ∈ T.additional, Known k F M X e.allowed e.id

def Pool (k : ℕ) (F M : Finset (Row α)) (X : Chart α) (T : Board) (L : List ℕ) :=
  ∀ i ∈ L, Known k F M X T.positions i

variable {T : Board} {C C' : Card} {L W V : List ℕ}

theorem mem_space : u ∈ space X L ↔ ∃ i ∈ L, X.val i = u := by
  simp only [space,List.mem_toFinset,List.mem_map]

theorem in_space (a : i ∈ L) : X.val i ∈ space X L := mem_space.mpr ⟨i,a,rfl⟩

theorem space_sub (X : Chart α) (g : ∀ i ∈ L, i ∈ W) : space X L ⊆ space X W := by
  intro u hu
  obtain ⟨i,a,rfl⟩ := mem_space.mp hu
  exact in_space (g i a)

theorem Known.mono (a : Known k F M X L i) (g : ∀ j ∈ L, j ∈ W) :
    Known k F M X W i :=
  ⟨a.1,a.2.mono (space_sub X g)⟩

theorem Known.size (a : Known k F M X L i) (h : Frame k F M) : #(X.val i) = k :=
  h.size _ a.2.1

theorem Correct.size (a : Correct k F M X C) (h : Frame k F M) : #(X.val C.id) = k :=
  h.rep_size a.mem

theorem Correct.single (a : Correct k F M X C) (n : C.priv.length = 1) :
    Sits k F M (X.val C.id) := by
  obtain ⟨i,b⟩ := List.length_eq_one_iff.mp n
  refine ⟨_,(a.options i (by simp [b])).2,fun p g => ?_⟩
  obtain ⟨j,r,rfl⟩ := a.full _ g
  have : j = i := by simpa [b] using r
  rw [this]

theorem Correct.known (a : Correct k F M X C) (h : Frame k F M) (l : C.id ∈ L)
    (j : i ∈ C.id :: C.priv) : Known k F M X L i := by
  rcases List.mem_cons.mp j with rfl | m
  · exact ⟨a.legal,h.in_scope a.mem (in_space l)⟩
  have g := a.options i m
  exact ⟨g.1,private_scope g.2 (in_space l)⟩

theorem Correct.options_mem (a : Correct k F M X C) (l : Legal X i)
    (g : Private k F M (X.val C.id) (X.val i)) : i ∈ C.priv := by
  obtain ⟨j,e,b⟩ := a.full _ g
  exact ((a.options j e).1.inj l).mp b ▸ e

theorem position_mem (e : C ∈ T.cards) : C.id ∈ T.positions :=
  List.mem_map.mpr ⟨C,e,rfl⟩

theorem Base.sub (a : Base k F M X T) : space X T.positions ⊆ M := by
  intro u hu
  obtain ⟨i,b,rfl⟩ := mem_space.mp hu
  obtain ⟨c,e,rfl⟩ := List.mem_map.mp b
  exact (a.rows c e).mem

theorem Base.initial (a : Base k F M X T)
    (s : ∀ e ∈ T.additional, ∀ i ∈ e.allowed, i ∈ T.positions) :
    Pool k F M X T T.initial := by
  intro i hi
  rcases List.mem_append.mp hi with b | b
  · obtain ⟨c,e,g⟩ := List.mem_flatMap.mp b
    exact (a.rows c e).known a.frame (position_mem e) g
  obtain ⟨c,e,rfl⟩ := List.mem_map.mp b
  exact (a.extra c e).mono (s c e)

theorem Known.scope (x : Known k F M X T.positions i) (h : Frame k F M)
    (s : ∀ c ∈ T.cards, near i c.id = true → c.id ∈ L) :
    Scope k F M (space X L) (X.val i) := by
  refine ⟨x.2.1,fun u y b => ?_⟩
  obtain ⟨j,g,rfl⟩ := mem_space.mp (x.2.2 _ y b)
  obtain ⟨c,e,rfl⟩ := List.mem_map.mp g
  exact in_space (s c e ((x.1.test (x.size h) _).mpr (rev b)))

theorem space_two (X : Chart α) (a b : ℕ) :
    space X [a,b] = {X.val a,X.val b} := by simp [space]

theorem space_three (X : Chart α) (a b c : ℕ) :
    space X [a,b,c] = {X.val a,X.val b,X.val c} := by simp [space]

end PrivateCover.Full.Finite
