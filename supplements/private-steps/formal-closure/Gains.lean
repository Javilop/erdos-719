module

public import Support
import all PrivateDirections

/-! Local gains after one step and two steps. The second row can be newly private. -/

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

theorem private_ne_any (a : v ∈ M) (p' : Private k F M u p) : v ≠ p :=
  fun e => p'.2.1 (e ▸ a)

theorem sub_triple (a : u ∈ M) (b : v ∈ M) (c : w ∈ M) :
    ({u,v,w} : Finset (Row α)) ⊆ M := by
  intro j hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl | rfl | rfl <;> assumption

theorem change_triple (uv : u ≠ v) (uw : u ≠ w) (p : Row α) :
    changeRow {u,v,w} u p = {p,v,w} := by
  rw [changeRow,erase_insert (by simp [uv,uw])]

theorem Scope.without (x : Scope k F M {u,v,w} p) (e : Avoid k p w) :
    Scope k F M {u,v} p := by
  refine ⟨x.1,fun j y b => ?_⟩
  have g := x.2 _ y b
  simp only [mem_insert,mem_singleton] at g ⊢
  rcases g with h | h | rfl
  · exact .inl h
  · exact .inr h
  · exact False.elim (disjoint_tests (rev b) e)

theorem Scope.only (x : Scope k F M {u,v} p) (e : Avoid k p v) :
    Scope k F M {u} p := by
  refine ⟨x.1,fun j y b => ?_⟩
  rcases mem_insert.mp (x.2 _ y b) with h | h
  · exact mem_singleton.mpr h
  rw [mem_singleton.mp h] at b
  exact False.elim (disjoint_tests (rev b) e)

theorem Trial.first (test : Trial k F M u v w) (a : u ∈ M) (b : v ∈ M) (c : w ∈ M)
    (uv : u ≠ v) (uw : u ≠ w) (p' : Private k F M u p) :
    OneMore k (remaining k F (M \ {u,v,w})) {p,v,w} := by
  have j := test.2 u (by simp) p (introduce (by simp) (sub_triple a b c) p')
  rwa [change_triple uv uw] at j

theorem Frame.gain (h : Frame k F M) (test : Trial k F M u v w)
    (a : u ∈ M) (b : v ∈ M) (c : w ∈ M) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (p' : Private k F M u p) (q' : Single k F M v q) (e : Touch k p q) :
    ∃ z, Scope k F M {u,v} z ∧ Touch k u z ∧ Touch k v z ∧ Avoid k z p := by
  have j := test.first a b c uv uw p'
  obtain ⟨z,hz,nz,vz,rest⟩ := j.1 v (by simp)
  have f := (scope_iff.mpr hz).without (rest w (by simp) vw.symm)
  have zp := rest p (by simp) (private_ne_any b p').symm
  refine ⟨z,f,?_,vz,zp⟩
  by_contra ng
  rw [pair_comm] at f
  have s := f.only (flip (not_touch.mp ng))
  have g := h.to_private b s vz (fun z => nz (z.symm ▸ (by simp : v ∈ ({p,v,w} : Finset _))))
  rw [q'.2 z g] at zp
  exact disjoint_tests (rev e) zp

theorem Frame.second (h : Frame k F M) (test : Trial k F M u v w)
    (a : u ∈ M) (b : v ∈ M) (c : w ∈ M) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (p' : Private k F M u p) (y : Scope k F M {u,v} q)
    (vq : Touch k v q) (qp : Avoid k q p) (qv : q ≠ v) :
    Positive k (remaining k F (M \ {u,v,w})) {q,p,w} := by
  have j := test.first a b c uv uw p'
  have qw := y.avoid c (by simp [uw.symm,vw.symm])
  have sq := h.size _ y.1
  have qp' := avoids_ne sq qp
  have qw' := avoids_ne sq qw
  have g : Private k (remaining k F (M \ {u,v,w})) {p,v,w} v q := by
    refine ⟨scope_iff.mp (y.mono ?_),by simp [qv,qw',qp'],vq,?_⟩
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi ⊢
      exact hi.imp_right .inl
    intro x hx xv
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact qp
    · exact False.elim (xv rfl)
    exact qw
  have x := j.2 _ (by simp) _ g
  rw [insert_comm p v,change_triple (private_ne_any b p') vw] at x
  exact x

theorem Frame.gain_two (h : Frame k F M) (test : Trial k F M u v w)
    (a : u ∈ M) (b : v ∈ M) (c : w ∈ M) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (p' : Private k F M u p) (y : Scope k F M {u,v} q)
    (vq : Touch k v q) (qp : Avoid k q p) (qv : q ≠ v)
    (no : ∀ r, Private k F M w r → Avoid k r p → Avoid k r q → False) :
    ∃ z, Scope k F M {u,v,w} z ∧ Touch k w z ∧ Avoid k z p ∧ Avoid k z q ∧
        (Touch k u z ∨ Touch k v z) := by
  have j := h.second test a b c uv uw vw p' y vq qp qv
  obtain ⟨z,hz,nz,wz,rest⟩ := j w (by simp)
  have zp := rest p (by simp) (private_ne_any c p').symm
  have zq := rest q (by simp) (avoids_ne (h.size _ y.1) (y.avoid c (by simp [uw.symm,vw.symm])))
  have f := scope_iff.mpr hz
  refine ⟨z,f,wz,zp,zq,?_⟩
  by_contra ng
  have s : Scope k F M {w} z := by
    refine ⟨f.1,fun x hx tx => ?_⟩
    have d := f.2 x hx tx
    simp only [mem_insert,mem_singleton] at d
    rcases d with rfl | rfl | rfl
    · exact False.elim (ng (.inl tx))
    · exact False.elim (ng (.inr tx))
    simp
  exact no z (h.to_private c s wz
    (fun z => nz (z.symm ▸ (by simp : w ∈ ({q,p,w} : Finset _))))) zp zq

end PrivateCover.Full
