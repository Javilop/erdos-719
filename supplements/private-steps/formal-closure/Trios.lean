module

public import Auxiliary
import all PrivateDirections

/-! Local three-row packings. A path uses the auxiliary private row. A top allows either forced corner. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

variable [Nonempty α]

variable {Y : Scene k F M}

variable {P C : Row α → Row α}

namespace Duo
variable (D' : Duo Y t P)

theorem aL_mem : D'.aL ∈ D'.holes := mem_insert_self _ _
theorem aR_mem : D'.aR ∈ D'.holes := mem_insert_of_mem (mem_singleton_self _)
theorem bL_mem : D'.bL ∈ D'.pins := mem_insert_self _ _
theorem bR_mem : D'.bR ∈ D'.pins := mem_insert_of_mem (mem_singleton_self _)

theorem tip_left : D'.tip ≠ D'.bL := fun e => D'.tip_pins (e.symm ▸ D'.bL_mem)
theorem tip_right : D'.tip ≠ D'.bR := fun e => D'.tip_pins (e.symm ▸ D'.bR_mem)

theorem right_size : #({D'.tip,D'.bR} : Row α) = 2 := pair_size D'.tip_right

theorem private_avoid : Avoid k (Y.P D'.right) t := D'.pair.second.2

end Duo

namespace Aux
variable (g' : Aux Y t P)

theorem b_size : #({g'.last,g'.pair.bL} : Row α) = 2 := pair_size g'.last_left
theorem c_size : #({g'.dir,g'.pair.aL} : Row α) = 2 :=
  pair_size (fun e => g'.dir_ok.2 (e.symm ▸ g'.pair.aL_mem))
theorem j_size : #({g'.dir,g'.pair.aR} : Row α) = 2 :=
  pair_size (fun e => g'.dir_ok.2 (e.symm ▸ g'.pair.aR_mem))
theorem p_size : #({g'.spur,g'.pair.tip,g'.pair.bL} : Row α) = 3 :=
  three_size g'.spur_tip g'.spur_left g'.pair.tip_left

theorem branch_dist {H : Row α} (e : g'.dir ∈ H) : 3 ≤ #(g'.pair.holes ∪ H) :=
  union_plus g'.pair.hole_size e g'.dir_ok.2

theorem pjD : Avoid k (Y.P g'.pair.right) g'.rowD := by
  apply (g'.pair.shapeR.avoid_iff g'.shapeD g'.pair.size).mpr
  have x : Disjoint ({g'.pair.tip,g'.pair.bR} : Row α) {g'.last,g'.pair.bL} := by
    simp [disjoint_left,g'.last_tip.symm,g'.pair.tip_left,
      g'.last_right.symm,g'.pair.b_ne.symm]
  rw [disjoint_iff_inter_eq_empty.mp x,union_idempotent,g'.pair.hole_size,card_empty]

theorem pjC : Avoid k (Y.P g'.pair.right) g'.rowC :=
  g'.pair.shapeR.separate g'.shapeC g'.pair.size (mem_insert_self _ _)
    (by simp [g'.spur_tip.symm,g'.pair.tip_left])
    (by rw [g'.pair.right_size];exact g'.branch_dist (mem_insert_self _ _))

theorem pjJ : Avoid k (Y.P g'.pair.right) g'.rowJ :=
  g'.pair.shapeR.separate g'.shapeJ g'.pair.size (mem_insert_self _ _) g'.pair.tip_pins
    (by rw [g'.pair.right_size];exact g'.branch_dist (mem_insert_self _ _))

theorem pjQ (e : g'.spur ≠ g'.pair.bR) : Avoid k (Y.P g'.pair.right) (Y.P g'.row) :=
  g'.pair.shapeR.separate g'.shapeP g'.pair.size (a := g'.pair.bR) (by simp)
    (by simp [e.symm,g'.pair.tip_right.symm,g'.pair.b_ne.symm])
    (by rw [g'.pair.right_size];exact g'.branch_dist (mem_insert_self _ _))

theorem dC : Avoid k g'.rowD g'.rowC :=
  g'.shapeD.separate g'.shapeC g'.pair.size (mem_insert_self _ _)
    (by simp [g'.last_spur,g'.last_left])
    (by rw [g'.b_size];exact g'.branch_dist (mem_insert_self _ _))

theorem dJ : Avoid k g'.rowD g'.rowJ :=
  g'.shapeD.separate g'.shapeJ g'.pair.size (mem_insert_self _ _) g'.last_pins
    (by rw [g'.b_size];exact g'.branch_dist (mem_insert_self _ _))

theorem dQ : Avoid k g'.rowD (Y.P g'.row) :=
  g'.shapeD.separate g'.shapeP g'.pair.size (mem_insert_self _ _)
    (by simp [g'.last_spur,g'.last_tip,g'.last_left])
    (by rw [g'.b_size];exact g'.branch_dist (mem_insert_self _ _))

def Pick (g : Aux Y t P) (r : Row α) :=
  (g.spur ≠ g.pair.bR ∧ r = Y.P g.row) ∨ (g.spur = g.pair.bR ∧ (r = g.rowC ∨ r = g.rowJ))

theorem third (s : g'.Pick r) : Scope k F M g'.block r ∧ Avoid k r t ∧
    Avoid k (Y.P g'.pair.right) r ∧ Avoid k g'.rowD r := by
  rcases s with ⟨e,rfl⟩ | ⟨e,rfl|rfl⟩
  · exact ⟨private_scope g'.neighbour.1.q (mem_insert_self _ _),
      g'.shapeP.outside_target g'.pair.size (by rw [g'.count];decide),g'.pjQ e,g'.dQ⟩
  · exact ⟨g'.scopeC,g'.shapeC.outside_target g'.pair.size g'.c_size.ge,g'.pjC,g'.dC⟩
  exact ⟨g'.scopeJ e,g'.shapeJ.outside_target g'.pair.size g'.j_size.ge,g'.pjJ,g'.dJ⟩

def trio (g : Aux Y t P) (r : Row α) := ({Y.P g.pair.right,g.rowD,r} : Finset (Row α))

theorem scopeR : Scope k F M g'.block (Y.P g'.pair.right) :=
  private_scope g'.pair.adj.1.q (by simp [block,Duo.edge])

theorem triple (s : g'.Pick r) :
    Packing k (g'.trio r) ∧ #(g'.trio r) = 3 ∧ ∀ x ∈ g'.trio r,
      Scope k F M g'.block x ∧ Avoid k x t := by
  obtain ⟨i,a,b,c⟩ := g'.third s
  have x := Y.frame.size _ g'.scopeR.1
  have y := Y.frame.size _ g'.scopeD.1
  refine ⟨triple_pack g'.pjD b c,three_size (avoids_ne x g'.pjD) (avoids_ne x b)
    (avoids_ne y c),?_⟩
  intro u hu
  simp only [trio,mem_insert,mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨g'.scopeR,g'.pair.private_avoid⟩
  · exact ⟨g'.scopeD,g'.shapeD.outside_target g'.pair.size g'.pair.hole_size.ge⟩
  exact ⟨i,a⟩

end Aux

end PrivateCover.Full
