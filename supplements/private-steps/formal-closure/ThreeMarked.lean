module

public import ThreeMark
import all PrivateDirections

/-! The relevant pending contacts at either end of a marked A pair have a unique opposite endpoint. -/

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

namespace Bond
variable (K : Bond Y A t u v w p a b d e l m f g)
include K

theorem fresh_edge (z : BL Y A s w q f d e m i j) (x : HasA Y q) :
    i ≠ a ∧ i ≠ l ∧ j ≠ a ∧ j ≠ l := by
  have c := K.fresh
  have r : v ≠ q := by
    intro n
    have d' : f ∈ v := by rw [n,z.right.row];simp [tri]
    rw [K.line.right.row,mem_tri] at d'
    grind only
  have i₁ : i ∉ v := fun y => disjoint_tests
    (Three.touch z.right.clean.2.2.2.2.1 (by simp [tri]) (by simp [tri]) y
      (by rw [K.line.right.row];simp [tri])) (z.right.priv.2.2.2 _ K.line.right.owner r)
  obtain ⟨y,h⟩ := x
  have n := z.right.at_A z.turn.dir h
  have j₁ : j ∉ v := by
    intro o
    have e' := plus Y.frame K.line.right.owner n.right.owner z.right.clean.2.2.2.2.2 o
      (by rw [K.line.right.row];simp [tri]) (by rw [n.right.row];simp [tri])
      (by rw [n.right.row];simp [tri])
    have b' := (Y.move K.line.right.single).lost.2
    rw [K.line.right.drop,e',n.right.alt] at b'
    exact b' (by simp [tri])
  rw [K.line.right.row,mem_tri] at i₁ j₁
  grind only

theorem determined (z : BL Y A s w q f d e m i j) (x : HasA Y q)
    (n : o = e ∨ o = d) (r : Scope 3 F M {w,q} (tri f o j)) : j = b := by
  by_contra ng
  have a₀ := K.line.left.clean
  have b₀ := K.line.right.clean
  have c₀ := K.line.diffs
  have d₀ := K.fresh
  have e₀ := z.right.clean
  have f₀ := z.diffs
  have g₀ := K.fresh_edge z x
  have y := K.scope
  rw [K.line.target] at y
  apply challenge5 Y.frame u v w q (tri b d e) (tri a d m) (tri a l e) (tri f i m) (tri f o j)
  · exact K.left.scope.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact y.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact private_scope K.line.right.priv (by simp)
  · exact private_scope z.right.priv (by simp)
  · exact r.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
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

theorem point (x : Work Y A w q) : Y.drop q = b := by
  obtain ⟨⟨s,h⟩,_,z⟩ := x
  have j := K.pair.left.at_B K.pair.dir h
  have n : ¬ Closed Y w q := by
    intro g'
    have r : p ≠ q := fun i =>
      K.pair.edge.tips ((congrArg Y.tip i).trans h.edge.2)
    exact (g' p K.right.mem K.pair.edge.1.ne.symm r).1 K.pair.edge.1.link
  rcases j.choice (.inr n) with y | y
  · exact K.determined j z (.inl rfl) y
  exact K.determined j z (.inr rfl) y

end Bond

theorem unique_mark (z : Mark Y A w) (x : Work Y A w q) (y : Work Y A w r) : q = r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,K⟩ := z
  exact x.typeB.drop_inj y.typeB ((K.point x).trans (K.point y).symm)

end PrivateCover.Full.Three
