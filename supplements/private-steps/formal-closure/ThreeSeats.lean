module

public import ThreeSpecial
import all PrivateDirections

/-! An unpaid internal row bde has precisely two owners. The second is determined by the pair de. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Three
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 3 F M}

structure Seat (Y : Scene 3 F M) (A : Finset (Row α)) (u w : Row α) (a b d e f : α) : Prop where
  left : Ink Y u a b d e
  dir : chooseDir Y u = b
  debt : Owed Y A u
  mem : w ∈ M
  row : w = tri d e f

omit [Nonempty α] in
theorem Ink.owners (z : Ink Y u a b d e) (j : Own 3 M (tri b d e) w) (n : w ≠ u) :
    d ∈ w ∧ e ∈ w := by
  obtain ⟨_,_,_,x,y,_⟩ := z.clean
  rcases one (rev j.2) with ⟨i,l⟩ | ⟨i,l⟩ | g
  · exact False.elim (n (plus Y.frame j.1 z.owner x i l
      (by rw [z.row];simp [tri]) (by rw [z.row];simp [tri])))
  · exact False.elim (disjoint_tests
      (touch y (by simp [tri]) (by simp [tri]) i l) (z.priv.2.2.2 w j.1 n))
  exact g

theorem Ink.seat (z : Ink Y u a b d e) (L : Fixed Y A) (h : chooseDir Y u = b)
    (x : Owed Y A u) : ∃ w f, Seat Y A u w a b d e f := by
  have y := x
  rw [Owed,z.inside_eq h] at y
  have ht : Target F M (tri b d e) := ⟨y.1,fun v => y.2 (L.all v)⟩
  have ex : ∃ w, Own 3 M (tri b d e) w ∧ w ≠ u := by
    by_contra ng
    have r := z.clean
    have p : Private 3 F M u (tri b d e) :=
      ⟨ht.1,ht.2,touch r.2.2.2.1 (by rw [z.row];simp [tri])
        (by rw [z.row];simp [tri]) (by simp [tri]) (by simp [tri]),
        fun w v n => not_touch.mp fun g => ng ⟨w,⟨v,rev g⟩,n⟩⟩
    have m := (Y.good _ z.single).2 _ p
    have j := (Y.move z.single).lost.2
    rw [z.drop,←m] at j
    exact j (by simp [tri])
  obtain ⟨w,j,n⟩ := ex
  obtain ⟨r,s⟩ := z.owners j n
  obtain ⟨f,g⟩ := pick_out (Y.frame.rep_size j.1) r s z.clean.2.2.2.2.2
  exact ⟨w,f,z,h,x,j.1,g⟩

namespace Seat

theorem own (z : Seat Y A u w a b d e f) : d ∈ w ∧ e ∈ w ∧ f ∈ w := by
  rw [z.row];simp [tri]

theorem ne (z : Seat Y A u w a b d e f) : u ≠ w := fun n =>
  (Y.move z.left.single).fresh.2 (by rw [z.left.tip,n];exact z.own.2.1)

theorem clean (z : Seat Y A u w a b d e f) : f ≠ a ∧ f ≠ b ∧ f ≠ d ∧ f ≠ e := by
  have g := Y.frame.pk _ z.left.owner _ z.mem z.ne
  rw [z.left.row] at g
  have s := rep (Y.frame.rep_size z.mem) z.row
  have h := shared g (by rw [←z.left.row,Y.frame.rep_size z.left.owner])
  have i := z.own
  exact ⟨fun e => h.2.1 ⟨e ▸ i.2.2,i.1⟩,
    fun e => h.2.2 ⟨e ▸ i.2.2,i.1⟩,s.2.1.symm,s.2.2.symm⟩

theorem exact_owner (z : Seat Y A u w a b d e f) (j : v ∈ M)
    (i : d ∈ v) (p : e ∈ v) : v = w :=
  plus Y.frame j z.mem z.left.clean.2.2.2.2.2 i p z.own.1 z.own.2.1

theorem scope (z : Seat Y A u w a b d e f) : Scope 3 F M {u,w} (tri b d e) := by
  refine ⟨z.left.inside_eq z.dir ▸ z.debt.1,fun v j g => ?_⟩
  by_cases n : v = u
  · exact mem_insert.mpr (.inl n)
  obtain ⟨i,p⟩ := z.left.owners ⟨j,g⟩ n
  simp [z.exact_owner j i p]

theorem gap (z : Seat Y A u w a b d e f) (L : Fixed Y A) :
    Gap F M A (tri b d e) w := by
  have y := z.debt
  rw [Owed,z.left.inside_eq z.dir] at y
  exact ⟨⟨y.1,fun h => y.2 (L.all h)⟩,y.2,z.mem,
    touch z.left.clean.2.2.2.2.2 z.own.1 z.own.2.1 (by simp [tri]) (by simp [tri])⟩

end Seat

theorem ready_form (Y : Scene 3 F M) (x : Gap F M A t u)
    (g : u = tri a b c) (i : a ∈ t) (j : b ∈ t) (z : Ready F M t u p) :
    ∃ d, d ∉ tri a b c ∧ (p = tri a c d ∨ p = tri b c d) := by
  have n := rep (Y.frame.rep_size x.2.2.1) g
  have r := Y.frame.movePrivate x.2.2.1 z.1
  have q := (Y.frame.moveTarget x.1 x.2.2).reverse
  have m := q.lost
  have v := r.lost.1
  have w := r.fresh.2
  have e := z.2
  have v : gone u p = a ∨ gone u p = b ∨ gone u p = c := mem_tri.mp (show gone u p ∈ tri a b c by rw [←g];exact v)
  have j' : gone u t = c := by
    have h := m.1
    have h : gone u t = a ∨ gone u t = b ∨ gone u t = c := mem_tri.mp (show gone u t ∈ tri a b c by rw [←g];exact h)
    exact (h.resolve_left (fun f => m.2 (f.symm ▸ i))).resolve_left (fun f => m.2 (f.symm ▸ j))
  refine ⟨_,by rw [←g];exact w,?_⟩
  rcases v with v | v | v
  · right
    rw [v] at r
    have y : Move (tri a b c) p a (gone p u) := by rw [←g];exact r
    exact (shift n.1 n.2.1 y).trans (rot _ _ _).symm
  · left
    rw [v] at r
    have y : Move (tri b a c) p b (gone p u) := by rw [swap,←g];exact r
    exact (shift n.1.symm n.2.2 y).trans (rot _ _ _).symm
  exact False.elim (e (v.trans j'.symm))

end PrivateCover.Full.Three
