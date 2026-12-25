module

public import ThreeMixed
import all PrivateDirections

/-! For a constrained endpoint without an A neighbor, a two-owner request is its unique pending edge. The opposite endpoint has no A neighbor. -/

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

theorem single_need (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f)
    (L : Fixed Y A) (x : NoA Y u) (r : Scope 3 F M {u,v} t)
    (q : Need Y A s u p) : v = p := by
  by_contra ng
  have v' := z.left.at_B z.dir q
  have o := (z.two y L x r).2
  by_cases e' : Scope 3 F M {u,p} s
  · have j := (v'.two y L x e').2
    exact ng (z.need.edge.drop_inj q.edge (z.right.drop.trans (o.tip.symm.trans j.tip)))
  have g : ¬Closed Y u p :=
    fun h => (h v z.right.owner z.need.edge.1.ne.symm ng).1 z.need.edge.1.link
  have h := v'.coincident y L x e' g
  have t' := L.base _ o.single
  rw [o.base,h] at t'
  exact q.1 ⟨_,t',by rw [v'.target];exact subset_insert _ _⟩

theorem two_no_A (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f)
    (L : Fixed Y A) (x : NoA Y u) (r : Scope 3 F M {u,v} t) : NoA Y v := by
  rintro ⟨p,h'⟩
  let h := Y.lost p v
  have j : AL Y v p a l m e h := z.right.at_A z.turn.dir h'
  obtain ⟨n,o⟩ := z.two y L x r
  have h₁ := z.turn.mixed_diff j
  have c := z.left.clean
  have c' := z.right.clean
  have d' := z.diffs
  have f' := y.clean
  have l' := (z.separate y).2
  have h₂ := j.diffs
  have w' : w ≠ p := fun i =>
    c'.2.2.2.2.2 (by rw [←j.right.drop,←o.drop,i])
  have i : h ≠ f := by
    intro g
    exact w' (plus Y.frame y.mem j.right.owner f'.2.2.2 y.own.2.2 y.own.2.1
      (by rw [j.right.row,g];simp [tri]) (by rw [j.right.row];simp [tri]))
  obtain ⟨ate,_,q⟩ := z.turn.mixed j
  rcases q with ⟨q,_⟩ | ⟨_,q⟩
  · apply challenge5 Y.frame u v w p (tri d f m) (tri h e l) (tri b d e) (tri a m e) (tri a l b)
    · exact private_scope o.priv (by simp)
    · exact private_scope j.right.priv (by simp)
    · exact y.scope.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
    · exact ate.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
    · exact q.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
    · exact can_avoid (by simp only [mem_tri];grind only)
  have ap : Avoid 3 (tri a m b) p := by
    rw [j.right.row]
    exact can_avoid (by simp only [mem_tri];grind only)
  rw [insert_comm,show ({p,v,u} : Finset (Row α)) = {u,v,p} by
    ext;simp only [mem_insert,mem_singleton];grind only] at q
  have j' := q.without ap
  rw [show tri a m b = tri a b m by rw [tri,tri,pair_comm]] at j'
  exact c.2.2.2.1 ((z.remote y L n x (.inr rfl) j').2)

theorem no_A (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f)
    (L : Fixed Y A) (x : NoA Y u) : NoA Y v := by
  by_cases r : Scope 3 F M {u,v} t
  · exact z.two_no_A y L x r
  by_cases h : Closed Y u v
  · rintro ⟨p,e'⟩
    have j : p ≠ u := fun n => e'.tips ((congrArg Y.tip n).trans z.need.edge.2.symm)
    exact (h p e'.1.v_mem j e'.1.ne.symm).2 e'.1.link
  have i := y.row
  rw [z.coincident y L x r h] at i
  exact z.supported y.mem i

end BL

theorem Need.no_A (z : Need Y A t u v) (L : Fixed Y A) (x : External Y A u) : NoA Y v := by
  obtain ⟨_,_,_,_,_,_,h⟩ := z.present
  obtain ⟨w,_,y⟩ := h.left.seat L h.dir x.2
  exact h.no_A y L x.1

end PrivateCover.Full.Three
