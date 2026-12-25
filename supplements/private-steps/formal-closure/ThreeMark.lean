module

public import ThreeAlign
import all PrivateDirections

/-! Two constrained endpoints outside A pairs produce another A pair whose defaults coincide with the original defaults, in reverse order. -/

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

structure Bond (Y : Scene 3 F M) (A : Finset (Row α)) (t u v w p : Row α)
    (a b d e l m f g : α) : Prop where
  fixed : Fixed Y A
  line : BL Y A t u v a b d e l m
  left : Seat Y A u w a b d e f
  right : Seat Y A v p a l m e g
  noL : NoA Y u
  noR : NoA Y v

def Mark (Y : Scene 3 F M) (A : Finset (Row α)) (w : Row α) :=
  ∃ t u v p a b d e l m f g, Bond Y A t u v w p a b d e l m f g

def HasA (Y : Scene 3 F M) (u : Row α) := ∃ v, TypeA Y u v

def Work (Y : Scene 3 F M) (A : Finset (Row α)) (u v : Row α) :=
  (∃ t, Need Y A t u v) ∧ HasA Y u ∧ HasA Y v

theorem Work.turn (x : Work Y A u v) : Work Y A v u := by
  obtain ⟨⟨t,z⟩,i,j⟩ := x
  exact ⟨⟨t,z.turn⟩,j,i⟩

theorem Work.typeB (x : Work Y A u v) : TypeB Y u v := x.1.choose_spec.edge

namespace Bond
variable (K : Bond Y A t u v w p a b d e l m f g)
include K

theorem turn : Bond Y A t v u p w a l m e b d g f :=
  ⟨K.fixed,K.line.turn,K.right,K.left,K.noR,K.noL⟩

theorem mark : Mark Y A w := ⟨_,_,_,_,_,_,_,_,_,_,_,_,K⟩

theorem scope : Scope 3 F M {u,v} t :=
  K.line.need.facing K.fixed ⟨K.noL,K.left.debt⟩ ⟨K.noR,K.right.debt⟩

theorem remote : f ≠ m ∧ Ink Y w d f e m := K.line.two K.left K.fixed K.noL K.scope

theorem pair : AL Y w p f d e m g := K.remote.2.turn.as_AL K.turn.remote.2.turn

theorem homes : home Y u = home Y p := by
  rw [K.line.left.home_eq,K.turn.remote.2.home_eq,pair_comm]

theorem fresh : f ≠ a ∧ f ≠ b ∧ f ≠ d ∧ f ≠ e ∧ f ≠ l ∧ f ≠ m := by
  obtain ⟨x₁,x₂,x₃,x₄⟩ := K.left.clean
  exact ⟨x₁,x₂,x₃,x₄,(K.line.separate K.left).2,K.remote.1⟩

end Bond

theorem Need.bond (z : Need Y A t u v) (L : Fixed Y A) (x : External Y A u)
    (y : External Y A v) : ∃ w p a b d e l m f g, Bond Y A t u v w p a b d e l m f g := by
  obtain ⟨_,_,_,_,_,_,r⟩ := z.present
  obtain ⟨_,_,s⟩ := r.left.seat L r.dir x.2
  obtain ⟨_,_,i⟩ := r.right.seat L r.turn.dir y.2
  exact ⟨_,_,_,_,_,_,_,_,_,_,L,r,s,i,x.1,y.1⟩

theorem mark_iff (z : TypeA Y u v) : Mark Y A u ↔ Mark Y A v := by
  have move {u v} (h : TypeA Y u v) (x : Mark Y A u) : Mark Y A v := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := x
    rw [matchA h j.pair.edge]
    exact j.turn.mark
  exact ⟨move z,move z.symm⟩

end PrivateCover.Full.Three
