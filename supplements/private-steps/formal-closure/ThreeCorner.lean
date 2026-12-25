module

public import ThreeConstrained
import all PrivateDirections

/-! The exceptional component. Three distinct outside positions would support the unpaid pairs de, em and dm. No pair test is imposed on the two original singles. -/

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

structure Knot (Y : Scene 3 F M) (A : Finset (Row α)) (t u v w p q : Row α)
    (a b d e l m f g h : α) : Prop where
  line : BL Y A t u v a b d e l m
  left : Seat Y A u w a b d e f
  right : Seat Y A v p a l m e g
  fixed : Fixed Y A
  closed : Closed Y u v
  mem : q ∈ M
  row : q = tri d m h
  apartU : q ≠ u
  apartV : q ≠ v

namespace Knot
variable (K : Knot Y A t u v w p q a b d e l m f g h)
include K

theorem turn : Knot Y A t v u p w q a l m e b d g f h :=
  ⟨K.line.turn,K.right,K.left,K.fixed,K.closed.turn,K.mem,K.row.trans (swap _ _ _),K.apartV,K.apartU⟩

theorem wide : f ≠ m := fun n =>
  K.line.free K.left.mem (K.left.row.trans (by rw [n])) K.fixed K.left.debt K.right.debt

theorem edge : h ≠ e := fun n =>
  K.line.free K.mem (K.row.trans (by rw [n,tri,tri,pair_comm m])) K.fixed
    K.left.debt K.right.debt

theorem gap : Gap F M A t q := by
  have y := K.line.touch K.mem (by rw [K.row];simp [tri]) (by rw [K.row];simp [tri])
  exact ⟨K.line.need.target,K.line.need.1,y⟩

theorem apartW : q ≠ w := fun n => K.edge
  (by
    have y := K.left.own.2.1
    rw [←n,K.row,mem_tri] at y
    have c := K.line.left.clean
    have r := K.line.right.clean
    grind only)

theorem apartP : w ≠ p := by
  intro n
  have y := K.right.own.1
  rw [←n,K.left.row,mem_tri] at y
  have b' := K.line.diffs
  have d' := K.line.right.clean
  have s := K.wide
  grind only

theorem distinct : f ≠ g ∧ f ≠ h := by
  have x := K.left.own
  have y := K.right.own
  have h' : d ∈ q ∧ h ∈ q := by rw [K.row];simp [tri]
  exact ⟨fun n => K.apartP (plus Y.frame K.left.mem K.right.mem K.left.clean.2.2.2
    x.2.2 x.2.1 (n.symm ▸ y.2.2) y.2.1),
    fun n => K.apartW (plus Y.frame K.mem K.left.mem K.left.clean.2.2.1
      (n.symm ▸ h'.2) h'.1 x.2.2 x.1)⟩

theorem fresh : h ≠ a ∧ h ≠ b ∧ h ≠ d ∧ h ≠ e ∧ h ≠ l ∧ h ≠ m := by
  have c := rep (Y.frame.rep_size K.mem) K.row
  have i := Y.frame.pk _ K.mem _ K.left.left.owner K.apartU
  have j := Y.frame.pk _ K.mem _ K.right.left.owner K.apartV
  rw [K.row,K.line.left.row] at i
  rw [K.row,K.line.right.row] at j
  have n := Y.frame.rep_size K.mem
  rw [K.row] at n
  have a' := shared i n
  have b' := shared j n
  simp only [mem_tri] at a' b'
  have r := K.edge
  grind only

theorem clean : f ≠ a ∧ f ≠ b ∧ f ≠ d ∧ f ≠ e ∧ f ≠ l ∧ f ≠ m ∧ f ≠ g ∧ f ≠ h := by
  obtain ⟨i,j,k',n⟩ := K.left.clean
  exact ⟨i,j,k',n,(K.line.separate K.left).2,K.wide,K.distinct⟩

end Knot

end PrivateCover.Full.Three
