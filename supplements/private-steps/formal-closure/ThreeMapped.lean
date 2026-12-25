module

public import ThreeRemote
import all PrivateDirections

/-! If the second owner is remote, the request has two owners and the remote position is single with its private row forced. In the coincident case the far endpoint is free. -/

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

namespace BL

theorem remote (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f)
    (L : Fixed Y A) (n : f ≠ m) (x : NoA Y u) (b' : i = d ∨ i = b)
    (r : Scope 3 F M {u,v} (tri a i m)) : Ink Y w d f e m ∧ i = d := by
  have g := y.gap L
  have h (p) (q : Ready F M (tri b d e) w p) : p = tri d f m ∧ i = d := by
    rcases z.inspect y L n q b' r with m' | m'
    swap
    · exact m'
    exfalso
    have only (p') (q' : Ready F M (tri b d e) w p') : p' = tri e f b := by
      rcases z.inspect y L n q' b' r with g' | g'
      · exact g'
      have p'' := Y.frame.close q.1 q'.1
      rw [m',g'.1] at p''
      have c := z.left.clean
      have j := z.right.clean
      have d' := z.diffs
      have f' := y.clean
      exact False.elim (disjoint_tests p'' (can_avoid (by simp only [mem_tri];grind only)))
    obtain ⟨j,o⟩ := L.identify g only
    have W : Ink Y w f e d b :=
      ⟨j,y.row.trans ((rot _ _ _).trans (by ext;simp only [mem_tri];grind only)),
        o.trans (swap _ _ _)⟩
    exact x ⟨_,z.left.edgeA W⟩
  obtain ⟨j,o⟩ := L.identify g fun p q => (h p q).1
  obtain ⟨p,q⟩ := L.ready g
  exact ⟨⟨j,y.row.trans (by ext;simp only [mem_tri];grind only),o⟩,(h p q).2⟩

theorem two (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f)
    (L : Fixed Y A) (x : NoA Y u) (r : Scope 3 F M {u,v} t) :
    f ≠ m ∧ Ink Y w d f e m := by
  have n : f ≠ m := by
    intro g
    have i := z.touch y.mem y.own.1 (g ▸ y.own.2.2)
    have h := r.2 _ y.mem i.2
    simp [y.ne.symm,(z.separate y).1.symm] at h
  rw [z.target] at r
  exact ⟨n,(z.remote y L n x (.inl rfl) r).1⟩

theorem coincident (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f)
    (L : Fixed Y A) (x : NoA Y u) (r : ¬Scope 3 F M {u,v} t) (h : ¬Closed Y u v) :
    f = m := by
  by_contra n
  exact z.left.clean.2.2.2.1 (z.remote y L n x (.inr rfl) (z.force r h)).2

theorem supported (z : BL Y A t u v a b d e l m) (j : w ∈ M) (i : w = tri d e m) :
    NoA Y v := by
  rintro ⟨r,h⟩
  have y := z.right.at_A z.turn.dir h
  have p := plus Y.frame y.right.owner j z.right.clean.2.2.2.2.2
    (by rw [y.right.row];simp [tri]) (by rw [y.right.row];simp [tri])
    (by rw [i];simp [tri]) (by rw [i];simp [tri])
  exact z.need.turn.noA h (p.symm ▸ z.touch j (by rw [i];simp [tri]) (by rw [i];simp [tri]))

theorem free (z : BL Y A t u v a b d e l m) (j : w ∈ M) (i : w = tri d e m)
    (L : Fixed Y A) (x : Owed Y A u) : ¬Owed Y A v := by
  intro h
  obtain ⟨p,g,s⟩ := L.all j
  have k := L.faces p g
  obtain ⟨r,o,_,rfl⟩ := card_eq_two.mp (show #p = 2 by omega)
  rw [i] at s
  rw [Owed,z.left.inside_eq z.dir] at x
  rw [Owed,z.right.inside_eq z.turn.dir] at h
  have q := z.need.1
  rw [z.target] at q
  have i₁ : ¬({r,o} : Row α) ⊆ tri b d e := fun y => x.2 ⟨_,g,y⟩
  have i₂ : ¬({r,o} : Row α) ⊆ tri l m e := fun y => h.2 ⟨_,g,y⟩
  have i₃ : ¬({r,o} : Row α) ⊆ tri a d m := fun y => q ⟨_,g,y⟩
  simp only [insert_subset_iff,singleton_subset_iff,mem_tri] at s i₁ i₂ i₃
  grind only

end BL

end PrivateCover.Full.Three
