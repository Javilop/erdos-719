module

public import ThreeOpposed
import all PrivateDirections

/-! All opposite requests at a constrained A pair have two owners and the same outside dropped point. -/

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

namespace Opp
variable (O : Opp Y A t s u w v p a b d e f l m g h)
include O

theorem split_two (x : Scope 3 F M {u,v} t) (y : Scope 3 F M {w,p} s) (n : m ≠ h) : False := by
  have i₁ := x
  have i₂ := y
  rw [O.left.target] at i₁
  rw [O.right.target] at i₂
  have a₀ := O.left.left.clean
  have b₀ := O.left.right.clean
  have c₀ := O.left.diffs
  have d₀ := O.right.right.clean
  have e₀ := O.right.diffs
  have f₀ := O.edge.diffs
  have g₀ := O.left.mixed_diff O.edge
  have h₀ := O.right.mixed_diff O.edge.turn
  apply challenge5 Y.frame u w v p (tri b d e) (tri a d m) (tri f d h) (tri a l e) (tri f g b)
  · exact O.bill.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact i₁.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact i₂.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact private_scope O.left.right.priv (by simp)
  · exact private_scope O.right.right.priv (by simp)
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

theorem both_extra (x : ¬Scope 3 F M {u,v} t) (y : ¬Scope 3 F M {w,p} s) : False := by
  have i₁ := (O.left.cross_rows O.edge x).1
  have i₂ := (O.right.cross_rows O.edge.turn y).1
  have j := O.no_tip x y
  have j' := O.turn.no_tip y x
  have a₀ := O.left.left.clean
  have b₀ := O.left.right.clean
  have c₀ := O.left.diffs
  have d₀ := O.right.right.clean
  have e₀ := O.right.diffs
  have f₀ := O.edge.diffs
  have g₀ := O.left.mixed_diff O.edge
  have h₀ := O.right.mixed_diff O.edge.turn
  apply challenge5 Y.frame u w v p (tri b d e) (tri a b m) (tri f e h) (tri a l e) (tri f g b)
  · exact O.bill.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact i₁.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact i₂.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact private_scope O.left.right.priv (by simp)
  · exact private_scope O.right.right.priv (by simp)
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

theorem one_extra (x : ¬Scope 3 F M {u,v} t) (y : Scope 3 F M {w,p} s) (n : g ≠ m) : False := by
  have i₁ := (O.left.cross_rows O.edge x).1
  have i₂ := y
  rw [O.right.target] at i₂
  have a₀ := O.left.left.clean
  have b₀ := O.left.right.clean
  have c₀ := O.left.diffs
  have d₀ := O.right.right.clean
  have e₀ := O.right.diffs
  have f₀ := O.edge.diffs
  have g₀ := O.left.mixed_diff O.edge
  have h₀ := O.right.mixed_diff O.edge.turn
  apply challenge5 Y.frame u w v p (tri b d e) (tri a b m) (tri f d h) (tri a l e) (tri f g b)
  · exact O.bill.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact i₁.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact i₂.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact private_scope O.left.right.priv (by simp)
  · exact private_scope O.right.right.priv (by simp)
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

theorem one_tip (x : ¬Scope 3 F M {u,v} t) (y : Scope 3 F M {w,p} s) (n : g = m) : False := by
  have i₁ := (O.left.cross_rows O.edge x).1
  have i₂ := y
  rw [O.right.target] at i₂
  have i₃ := O.alternate x n
  have a₀ := O.left.left.clean
  have b₀ := O.left.right.clean
  have c₀ := O.left.diffs
  have d₀ := O.right.right.clean
  have e₀ := O.right.diffs
  have f₀ := O.edge.diffs
  have g₀ := O.left.mixed_diff O.edge
  have h₀ := O.right.mixed_diff O.edge.turn
  apply challenge5 Y.frame u w v p (tri b d e) (tri a b m) (tri f d h) (tri a l e) (tri f e m)
  · exact O.bill.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact i₁.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact i₂.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact private_scope O.left.right.priv (by simp)
  · exact i₃.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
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

theorem pair_scope : Scope 3 F M {u,v} t := by
  by_contra x
  by_cases y : Scope 3 F M {w,p} s
  · by_cases n : g = m
    · exact O.one_tip x y n
    exact O.one_extra x y n
  exact O.both_extra x y

theorem same_drop : m = h := by_contra (O.split_two O.pair_scope O.turn.pair_scope)

end Opp

theorem align (z : TypeA Y u w) (x : Owed Y A u) (j : Need Y A t u v) (i : Need Y A s w p) :
    Y.drop v = Y.drop p := by
  have e := AL.of_edge z
  exact Opp.same_drop ⟨e,e.left.at_B e.dir j,e.right.at_B e.turn.dir i,x⟩

theorem unique_owed (z : TypeA Y u w) (x : Owed Y A u) (i : Need Y A s w p)
    (j : Need Y A t u v) (k' : Need Y A r u q) : v = q :=
  j.edge.drop_inj k'.edge ((align z x j i).trans (align z x k' i).symm)

end PrivateCover.Full.Three
