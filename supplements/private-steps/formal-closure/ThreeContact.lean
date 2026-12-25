module

public import ThreeCorner
import all PrivateDirections

/-! Privacy and the component hypothesis imply complete contact between the available rows at the third owner and those at either side. -/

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

namespace Knot
variable (K : Knot Y A t u v w p q a b d e l m f g h)
include K

theorem at_side (x : Ready F M (tri b d e) w r) :
    ∃ i, i ∉ tri d e f ∧ (r = tri d f i ∨ r = tri e f i) :=
  ready_form Y (K.left.gap K.fixed) K.left.row (by simp [tri]) (by simp [tri]) x

theorem at_peak (x : Ready F M t q r) :
    ∃ i, i ∉ tri d m h ∧ (r = tri d h i ∨ r = tri m h i) :=
  ready_form Y K.gap K.row (by rw [K.line.target];simp [tri])
    (by rw [K.line.target];simp [tri]) x

theorem side_safe (x : Ready F M (tri b d e) w r) :
    Avoid 3 r (tri a l e) ∧ Avoid 3 r (tri a d m) ∧ Avoid 3 r (tri b d e) := by
  obtain ⟨i,n,g'⟩ := K.at_side x
  have v' := (K.line.separate K.left).1
  obtain ⟨c,j'⟩ := K.closed w K.left.mem K.left.ne.symm v'.symm
  have y : Avoid 3 (tri a b e) r := not_touch.mp fun t' =>
    c ⟨_,_,K.line.left.priv,x.1,t'⟩
  have r₀ := x.1.2.2.2 _ K.line.left.owner K.left.ne
  have r₁ := x.1.2.2.2 _ K.mem K.apartW
  rw [K.line.left.row] at r₀
  rw [K.row] at r₁
  have r₂ := shared (flip r₀) (K.line.left.row ▸ Y.frame.rep_size K.line.left.owner)
  have r₃ := shared (flip r₁) (K.row ▸ Y.frame.rep_size K.mem)
  have r₄ := shared y (Y.frame.private_size K.line.left.priv)
  refine ⟨not_touch.mp (fun t' => j' ⟨_,_,K.line.right.priv,x.1,rev t'⟩),?_⟩
  have a₀ := K.line.left.clean
  have b₀ := K.line.right.clean
  have c₀ := K.line.diffs
  have d₀ := K.clean
  have e₀ := K.turn.clean
  have f₀ := K.fresh
  rw [mem_tri] at n
  rcases g' with rfl | rfl <;>
    simp only [mem_tri] at r₂ r₃ r₄ <;> constructor <;>
    apply can_avoid <;> simp only [mem_tri] <;> grind only

theorem peak_safe (x : Ready F M t q r) :
    Avoid 3 r (tri a l e) ∧ Avoid 3 r (tri a d m) ∧ Avoid 3 r (tri b d e) := by
  obtain ⟨i,n,g'⟩ := K.at_peak x
  have j' := (K.closed q K.mem K.apartU K.apartV).2
  have r₀ := x.1.2.2.2 _ K.line.left.owner K.apartU.symm
  have r₁ := x.1.2.2.2 _ K.line.right.owner K.apartV.symm
  have r₂ := x.1.2.2.2 _ K.left.mem K.apartW.symm
  rw [K.line.left.row] at r₀
  rw [K.line.right.row] at r₁
  rw [K.left.row] at r₂
  have r₃ := shared (flip r₀) (K.line.left.row ▸ Y.frame.rep_size K.line.left.owner)
  have r₄ := shared (flip r₁) (K.line.right.row ▸ Y.frame.rep_size K.line.right.owner)
  have r₅ := shared (flip r₂) (K.left.row ▸ Y.frame.rep_size K.left.mem)
  refine ⟨not_touch.mp (fun t' => j' ⟨_,_,K.line.right.priv,x.1,rev t'⟩),?_⟩
  have a₀ := K.line.left.clean
  have b₀ := K.line.right.clean
  have c₀ := K.line.diffs
  have d₀ := K.clean
  have e₀ := K.turn.clean
  have f₀ := K.fresh
  rw [mem_tri] at n
  rcases g' with rfl | rfl <;>
    simp only [mem_tri] at r₃ r₄ r₅ <;> constructor <;>
    apply can_avoid <;> simp only [mem_tri] <;> grind only

theorem meet (x : Ready F M t q r) (y : Ready F M (tri b d e) w s) : Touch 3 r s := by
  by_contra ng
  obtain ⟨v₁,v₂,v₃⟩ := K.peak_safe x
  obtain ⟨w₁,w₂,w₃⟩ := K.side_safe y
  have c := K.line.triple K.mem (by rw [K.row];simp [tri]) (by rw [K.row];simp [tri])
  rw [K.line.target] at c
  have a₀ := K.line.left.clean
  have b₀ := K.line.right.clean
  have c₀ := K.line.diffs
  apply challenge5 Y.frame u v w q r s (tri a l e) (tri a d m) (tri b d e)
  · exact private_scope x.1 (by simp)
  · exact private_scope y.1 (by simp)
  · exact private_scope K.line.right.priv (by simp)
  · exact c.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact K.left.scope.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact not_touch.mp ng
  · exact v₁
  · exact v₂
  · exact v₃
  · exact w₁
  · exact w₂
  · exact w₃
  · exact can_avoid (by simp only [mem_tri];grind only)
  · exact can_avoid (by simp only [mem_tri];grind only)
  · exact can_avoid (by simp only [mem_tri];grind only)

end Knot

end PrivateCover.Full.Three
