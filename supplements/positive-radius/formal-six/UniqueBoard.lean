module

public import TwoExtensions
import all PrivateDirections

/-! Every completion in a restriction occurs in the dictionary of representatives, private rows, and rows common to two representatives. -/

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


def jointMasks (a b : ℕ) := (around a b).filter fun z =>
  near a z && near z a && near b z && near z b

def dictionary (T : Board) := T.initial ++ T.positions.flatMap fun i =>
  T.positions.flatMap fun j => jointMasks i j

def regionOf (F M : Finset (Row α)) (X : Chart α) (T : Board) :=
  remaining 4 F (M \ space X T.positions)

theorem in_dictionary (o : Opt F M) (h : Base 4 F M X T) (hp : p ∈ regionOf F M X T) :
    ∃ i ∈ dictionary T, Says X p i := by
  have g : Scope 4 F M (space X T.positions) p := scope_iff.mpr hp
  obtain ⟨u,a,b⟩ := o.owns g.1
  obtain ⟨i,hi,rfl⟩ := mem_space.mp (g.2 u a b)
  obtain ⟨C,c,rfl⟩ := List.mem_map.mp hi
  have x := h.rows C c
  have id' : Says X (X.val C.id) C.id := ⟨x.legal,rfl⟩
  have initial {m : ℕ} (e : m ∈ C.id :: C.priv) : m ∈ dictionary T :=
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨C,c,e⟩))))
  by_cases z : ∃ v ∈ M, v ≠ X.val C.id ∧ Touch 4 v p
  · obtain ⟨v,q,n,r⟩ := z
    obtain ⟨j,hj,rfl⟩ := mem_space.mp (g.2 v q r)
    obtain ⟨D,d,rfl⟩ := List.mem_map.mp hj
    have y := h.rows D d
    have id'' : Says X (X.val D.id) D.id := ⟨y.legal,rfl⟩
    have sp := o.family.size _ g.1
    obtain ⟨l,e,s⟩ := id'.around id'' (x.size h.frame) (y.size h.frame) sp
      (o.pk _ a _ q n.symm) b r
    have f : l ∈ jointMasks C.id D.id := by
      simp only [jointMasks,List.mem_filter,Bool.and_eq_true]
      exact ⟨e,⟨⟨⟨(id'.near s (x.size h.frame)).mpr b,(s.near id' sp).mpr (rev b)⟩,
        (id''.near s (y.size h.frame)).mpr r⟩,(s.near id'' sp).mpr (rev r)⟩⟩
    exact ⟨l,List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,position_mem c,
      List.mem_flatMap.mpr ⟨_,position_mem d,f⟩⟩)),s⟩
  by_cases m : p ∈ M
  · have eq : p = X.val C.id := by_contra fun ng =>
      z ⟨p,m,ng,touch_self (o.family.size _ g.1)⟩
    exact ⟨C.id,initial List.mem_cons_self,x.legal,eq.symm⟩
  have pr : Private 4 F M (X.val C.id) p := ⟨g.1,m,b,fun _ e n => flip
    (not_touch.mp (fun r => z ⟨_,e,n,r⟩))⟩
  obtain ⟨j,e,rfl⟩ := x.full p pr
  exact ⟨j,initial (List.mem_cons_of_mem _ e),(x.options j e).1,rfl⟩

def ready (T : Board) (L W : List ℕ) (i : ℕ) :=
  decide (T.cards.length ≤ 3) && decide (W.length + 1 = T.cards.length) && ((i :: W).all fun j => decide (j ∈ L)) &&
    apart (i :: W)

theorem ready_pool (l : Finite.Pool 4 F M X T L) (r : ready T L W a₁ = true) :
    Finite.Pool 4 F M X T (a₁ :: W) := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at r
  exact fun _ e => l _ (r.1.2 _ e)

theorem ready_extends (h : Base 4 F M X T) (l : Finite.Pool 4 F M X T L)
    (r : ready T L W a₁ = true) : Extends (regionOf F M X T) (space X W) (X.val a₁) := by
  have i := ready_pool l r a₁ List.mem_cons_self
  refine ⟨scope_iff.mp i.2,?_⟩
  intro u e
  obtain ⟨j,q,rfl⟩ := mem_space.mp e
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,apart,Bool.and_eq_true] at r
  exact (i.1.avoid (i.size h.frame) _).mp (Bool.not_eq_true' _ |>.mp
    (List.all_eq_true.mp r.2.1 _ q))

theorem extensions (o : Opt F M) (h : Base 4 F M X T) (l : Finite.Pool 4 F M X T L)
    (r : ready T L W a₁ = true) :
    ∃ p, p ≠ X.val a₁ ∧ Extends (regionOf F M X T) (space X W) p ∧
      ∀ q, q ≠ X.val a₁ → Extends (regionOf F M X T) (space X W) q → q = p := by
  have w : Finite.Pool 4 F M X T W :=
    fun _ e => ready_pool l r _ (List.mem_cons_of_mem _ e)
  have f := ready_extends h l r
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,apart,Bool.and_eq_true] at r
  obtain ⟨s,a⟩ := separated h.frame w r.2.2
  have small : #(space X T.positions) ≤ 3 :=
    (List.toFinset_card_le _).trans ((by simp [Board.positions] :
      (T.positions.map X.val).length ≤ T.cards.length).trans (of_decide_eq_true r.1.1.1))
  have b := o.on_subset h.sub small
  refine f.singleton b.1 ?_ a ?_
  · intro p hp
    obtain ⟨i,y,rfl⟩ := mem_space.mp hp
    exact scope_iff.mp (w _ y).2
  intro R g q
  rw [s,of_decide_eq_true r.1.1.2]
  exact (b.2 _ g q).trans ((List.toFinset_card_le _).trans (by simp [Board.positions]))

end PrivateCover.Full.Unique
