module

public import ThreeForce
import all PrivateDirections

/-! Mixed I and the six-row augmentation exclude the remaining exceptional component. -/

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

theorem Ink.as_AL (x : Ink Y u a b d e) (y : Ink Y v f e d b) : AL Y u v a b d e f := by
  have g := x.edgeA y
  have z' := x.at_A ((chooseA g).trans y.tip) g
  rw [←(z'.right.match_base y).1]
  exact z'

namespace Knot
variable (K : Knot Y A t u v w p q a b d e l m f g h)
include K

theorem reject (x : Ready F M t q (tri d h i)) : False := by
  obtain ⟨x₁,x₂,x₃⟩ := K.forced x
  have g' := x₁.as_AL x₃
  have h' := x₁.edgeB x₂ K.apartW
  obtain ⟨y₁,y₂⟩ := g'.true_mix h' x₂.drop
  have y₃ := K.line.triple K.mem (by rw [K.row];simp [tri]) (by rw [K.row];simp [tri])
  rw [K.line.target] at y₃
  have a₀ := K.line.left.clean
  have b₀ := K.line.right.clean
  have c₀ := K.line.diffs
  have d₀ := K.clean
  have e₀ := K.turn.clean
  have f₀ := K.fresh
  apply challenge6 Y.frame u v w p q (tri a b e) (tri d f g) (tri d h e) (tri h m g) (tri a d m) (tri l m e)
  · exact private_scope K.line.left.priv (by simp)
  · exact private_scope x₂.priv (by simp)
  · exact y₁.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact y₂.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact y₃.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact K.right.scope.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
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
  · exact can_avoid (by simp only [mem_tri];grind only)
  · exact can_avoid (by simp only [mem_tri];grind only)
  · exact can_avoid (by simp only [mem_tri];grind only)
  · exact can_avoid (by simp only [mem_tri];grind only)
  · exact can_avoid (by simp only [mem_tri];grind only)

theorem impossible : False := by
  obtain ⟨r,j⟩ := K.fixed.ready K.gap
  obtain ⟨_,_,rfl|rfl⟩ := K.at_peak j
  · exact K.reject j
  exact K.turn.reject j

end Knot

theorem Need.facing (z : Need Y A t u v) (L : Fixed Y A)
    (x : External Y A u) (y : External Y A v) : Scope 3 F M {u,v} t := by
  obtain ⟨_,_,_,_,_,_,r⟩ := z.present
  obtain ⟨_,_,s⟩ := r.left.seat L r.dir x.2
  obtain ⟨_,_,s'⟩ := r.right.seat L r.turn.dir y.2
  by_contra ng
  by_cases c : Closed Y u v
  · obtain ⟨_,_,j,h₁,h₂,g,_⟩ := r.third ng
    exact Knot.impossible ⟨r,s,s',L,c,j,g,h₁,h₂⟩
  have w' := s.row
  rw [r.coincident s L x.1 ng c] at w'
  exact r.free s.mem w' L x.2 y.2

theorem Need.exclusive (z : Need Y A t u v) (L : Fixed Y A)
    (x : External Y A u) (y : External Y A v) (z' : Need Y A s u w) : v = w := by
  obtain ⟨_,_,_,_,_,_,r⟩ := z.present
  obtain ⟨_,_,j⟩ := r.left.seat L r.dir x.2
  exact r.single_need j L x.1 (z.facing L x y) z'

end PrivateCover.Full.Three
