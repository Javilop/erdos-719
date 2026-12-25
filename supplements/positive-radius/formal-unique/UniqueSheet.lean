module

public import UniqueSupport
import all PrivateDirections

/-! A checked list of representatives and their local private choices. The board and its forced additional masks provide all allowed rows. -/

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


abbrev Slot := ℕ × ℕ
abbrev Pose := List Slot

def readSlot (X : Chart α) (e : Slot) : Entry α := (X.val e.1,X.val e.2)
def roster (X : Chart α) (G : Pose) := (G.map (readSlot X)).toFinset

structure Sheet where
  board : Board
  extra : List ℕ
  support : ℕ
  states : List Pose

def Sheet.pool (D : Sheet) := D.board.initial ++ D.extra
def Sheet.start (D : Sheet) : Pose := D.board.cards.map fun c => (c.id,c.priv.headD 0)
def group (X : Chart α) (D : Sheet) := space X D.board.positions

structure Trusted (Y : Scene 4 F M) (X : Chart α) (D : Sheet) : Prop where
  empty : X.core = ∅
  legal : Legal X D.support
  base : Base 4 F M X D.board
  pool : Finite.Pool 4 F M X D.board D.pool

variable {Y : Scene 4 F M} {D' : Sheet} {G H' : Pose} {j' : Slot} {i' : Entry α}

theorem mem_roster : i' ∈ roster X G ↔ ∃ e ∈ G, readSlot X e = i' := by
  rw [roster,List.mem_toFinset,List.mem_map]

theorem in_roster (a : j' ∈ G) : readSlot X j' ∈ roster X G :=
  mem_roster.mpr ⟨_,a,rfl⟩

theorem Trusted.known (t : Trusted Y X D') (e : a₁ ∈ D'.pool) :
    Legal X a₁ ∧ Scope 4 F M (group X D') (X.val a₁) := t.pool _ e

theorem Trusted.size (t : Trusted Y X D') (e : a₁ ∈ D'.pool) : #(X.val a₁) = 4 :=
  (t.pool _ e).size Y.frame

def onSheet (D : Sheet) (G : Pose) :=
  G.all fun e => decide (e.1 ∈ D.pool) && decide (e.2 ∈ D.pool) &&
    insideMask e.1 D.support && insideMask e.2 D.support && e.1 != e.2 && near e.1 e.2

structure LegalSlot (D : Sheet) (e : Slot) : Prop where
  fst : e.1 ∈ D.pool
  snd : e.2 ∈ D.pool
  l : insideMask e.1 D.support = true
  r : insideMask e.2 D.support = true
  ne : e.1 ≠ e.2
  hit : near e.1 e.2 = true

theorem on_slot (e : onSheet D' G = true) (m : j' ∈ G) : LegalSlot D' j' := by
  have g := List.all_eq_true.mp e _ m
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at g
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,h⟩ := g
  exact ⟨a,b,c,d,f,h⟩

theorem good_slot (t : Trusted Y X D') (p : onSheet D' G = true) :
    Proper F (roster X G) := by
  intro i e
  obtain ⟨j,f,rfl⟩ := mem_roster.mp e
  have a := on_slot p f
  have l := t.known a.fst
  have r := t.known a.snd
  exact ⟨l.2.1,r.2.1,mt (l.1.inj r.1).mp a.ne,(l.1.test (t.size a.fst) _).mp a.hit⟩

theorem scope_slot (t : Trusted Y X D') (p : onSheet D' G = true)
    (u : Row α) (m : Uses (roster X G) u) : Scope 4 F M (group X D') u := by
  obtain ⟨i,e,d⟩ := m
  obtain ⟨j,f,rfl⟩ := mem_roster.mp e
  have a := on_slot p f
  rcases d with rfl | rfl
  · exact (t.known a.fst).2
  exact (t.known a.snd).2

def ordered : Pose → Bool
  | [] => true
  | i :: l => (l.all fun j => !near i.1 j.1 && !near i.2 j.1 && !near j.2 i.1) && ordered l

theorem slots_valid (t : Trusted Y X D') (p : onSheet D' G = true) (g : ordered G = true) :
    Valid F (roster X G) ∧ (G.map (readSlot X)).Nodup := by
  induction G with
  | nil =>
    refine ⟨⟨good_slot t p,?_,?_⟩,by simp⟩ <;> simp [roster]
  | cons i l ih =>
    rw [ordered,Bool.and_eq_true] at g
    have e := on_slot p (show i ∈ i :: l from List.mem_cons_self)
    have s : onSheet D' l = true := by
      rw [onSheet,List.all_cons,Bool.and_eq_true] at p
      exact p.2
    obtain ⟨v,n⟩ := ih s g.2
    have cmp (a) (h : a ∈ roster X l) :
        Avoid 4 (X.val i.1) a.1 ∧ Avoid 4 (X.val i.2) a.1 ∧ Avoid 4 a.2 (X.val i.1) := by
      obtain ⟨j,u,rfl⟩ := mem_roster.mp h
      have z := on_slot s u
      have o := List.all_eq_true.mp g.1 j u
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at o
      exact ⟨((t.known e.fst).1.avoid (t.size e.fst) _).mp o.1.1,
        ((t.known e.snd).1.avoid (t.size e.snd) _).mp o.1.2,
        ((t.known z.snd).1.avoid (t.size z.snd) _).mp o.2⟩
    have r : roster X (i :: l) = insert (readSlot X i) (roster X l) := by simp [roster]
    refine ⟨⟨good_slot t p,?_,?_⟩,?_⟩
    · rw [r]
      intro a h b k d
      rcases mem_insert.mp h with rfl | u <;> rcases mem_insert.mp k with rfl | w
      · exact False.elim (d rfl)
      · exact (cmp _ w).1
      · exact flip (cmp _ u).1
      exact v.apart _ u _ w d
    · rw [r]
      intro a h b k d
      rcases mem_insert.mp h with rfl | u <;> rcases mem_insert.mp k with rfl | w
      · exact False.elim (d rfl)
      · exact (cmp _ w).2.1
      · exact (cmp _ u).2.2
      exact v.alone _ u _ w d
    rw [List.map_cons,List.nodup_cons]
    exact ⟨fun h => avoids_ne (t.size e.fst) (cmp _ (List.mem_toFinset.mpr h)).1 rfl,n⟩

end PrivateCover.Full.Unique
