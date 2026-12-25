module

public import ThreeContact
import all PrivateDirections

/-! The third owner can use either side initially. A choice on one side uniquely determines all three available rows. -/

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

theorem far (x : Ready F M t q (tri d h i)) (y : Ready F M (tri l m e) p r) :
    i = g ∧ r = tri e g h := by
  obtain ⟨j,n,z'⟩ := K.turn.at_side y
  have y' := x.1.2.2.2 _ K.left.mem K.apartW.symm
  have p' := y.1.2.2.2 _ K.left.mem K.apartP
  have q' := y.1.2.2.2 _ K.mem K.turn.apartW
  rw [K.left.row] at y' p'
  rw [K.row] at q'
  have r₀ := shared (flip y') (K.left.row ▸ Y.frame.rep_size K.left.mem)
  have r₁ := shared (flip p') (K.left.row ▸ Y.frame.rep_size K.left.mem)
  have r₂ := shared (flip q') (K.row ▸ Y.frame.rep_size K.mem)
  have r₃ := one (K.turn.meet x y)
  have r₄ := Three.distinct (Y.frame.private_size x.1)
  have a₀ := K.line.left.clean
  have b₀ := K.line.right.clean
  have c₀ := K.line.diffs
  have d₀ := K.clean
  have e₀ := K.turn.clean
  have f₀ := K.fresh
  rw [mem_tri] at n
  rcases z' with rfl | rfl <;>
    simp only [mem_tri] at r₀ r₁ r₂ r₃ <;> grind only

theorem near (x : Ready F M t q (tri d h g)) (y : Ready F M (tri b d e) w r) :
    r = tri d f g := by
  obtain ⟨j,n,z'⟩ := K.at_side y
  have q' := y.1.2.2.2 _ K.mem K.apartW
  rw [K.row] at q'
  have r₂ := shared (flip q') (K.row ▸ Y.frame.rep_size K.mem)
  have r₃ := one (K.meet x y)
  have a₀ := K.line.left.clean
  have b₀ := K.line.right.clean
  have c₀ := K.line.diffs
  have d₀ := K.clean
  have e₀ := K.turn.clean
  have f₀ := K.fresh
  rw [mem_tri] at n
  rcases z' with rfl | rfl <;>
    simp only [mem_tri] at r₂ r₃ <;> grind only

theorem forced (x : Ready F M t q (tri d h i)) :
    Ink Y q d h m g ∧ Ink Y w d f e g ∧ Ink Y p e g m h := by
  have y := K.left.gap K.fixed
  have z' := K.right.gap K.fixed
  obtain ⟨y₁,y₂⟩ := K.fixed.ready y
  obtain ⟨z₁,z₂⟩ := K.fixed.ready z'
  have r := (K.far x z₂).1
  subst i
  have f' := K.near x y₂
  have only (s) (a' : Ready F M t q s) : s = tri d h g := by
    obtain ⟨j,_,rfl|rfl⟩ := K.at_peak a'
    · rw [(K.far a' z₂).1]
    have n := (K.turn.far a' y₂).2
    have d' : d ∈ y₁ := by rw [f'];simp [tri]
    have c := K.line.left.clean
    have k := K.clean
    have h' := K.fresh
    rw [n,mem_tri] at d'
    grind only
  obtain ⟨s₁,s₂⟩ := K.fixed.identify K.gap only
  obtain ⟨p₁,p₂⟩ := K.fixed.identify y fun _ a' => K.near x a'
  obtain ⟨j₁,j₂⟩ := K.fixed.identify z' fun _ a' => (K.far x a').2
  exact ⟨⟨s₁,K.row.trans (by ext;simp only [mem_tri];grind only),s₂⟩,
    ⟨p₁,K.left.row.trans (by ext;simp only [mem_tri];grind only),p₂⟩,
    ⟨j₁,K.right.row.trans (by ext;simp only [mem_tri];grind only),
      j₂⟩⟩

end Knot

end PrivateCover.Full.Three
