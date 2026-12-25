module

public import BadSets
public import ClosureAudit
import all PrivateDirections

/-! The all-rank and radius-two interfaces, intermediate steps, and malformed tree tests. -/

@[expose] public section
noncomputable section
namespace PrivateCover.RankAudit
open Finset
open scoped Classical
set_option autoImplicit false

open Full Full.Four Submission Full.Finite

variable {α : Type*} [DecidableEq α] {k : ℕ}
variable {F M I D : Finset (Finset α)} {u v w p t : Finset α}

theorem checkGlobal (rank : 3 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (mx : ∀ R ⊆ F, packing k R → #R ≤ #M) (test : passes k F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a + 1 = k) ∧ #C ≤ (k - 1) * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  global_all rank size sub pk mx test

theorem checkLocal (rank : 3 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (mx : ∀ R ⊆ F, packing k R → #R ≤ #M) (ds : D ⊆ M)
    (positive : ∀ u ∈ M \ D, ∃ p, replacement k F M u p) (test : triples k F M D) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a + 1 = k) ∧ #C ≤ (k - 1) * #M + #D ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  local_all rank size sub pk mx ds positive test

theorem checkFour (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (mx : ∀ R ⊆ F, packing 4 R → #R ≤ #M) (test : passes 4 F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ #C ≤ 3 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  four_steps size sub pk mx test

theorem checkRadius (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (mx : ∀ R ⊆ F, packing 4 R → #R ≤ #M)
    (test : ∀ N ⊆ F, packing 4 N → (∀ R ⊆ F, packing 4 R → #R ≤ #N) →
      #(M \ N) ≤ 2 → ∀ u ∈ N, ∃ p ∈ F, p ∉ N ∧ 4 ≤ #(u ∩ p) + 1 ∧
        ∀ v ∈ N, v ≠ u → #(p ∩ v) + 2 ≤ 4) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ #C ≤ 3 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  four_radius size sub pk mx test

theorem checkEmpty (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (mx : ∀ R ⊆ F, packing 4 R → #R ≤ #M)
    (bad : ¬∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ #C ≤ 3 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t) :
    ∃ N ⊆ F, packing 4 N ∧ (∀ R ⊆ F, packing 4 R → #R ≤ #N) ∧
      #(M \ N) ≤ 2 ∧ ∃ u ∈ N, ¬∃ p, replacement 4 F N u p :=
  four_empty size sub pk mx bad

theorem checkRadiusEq (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (mx : Maximum k F M) : nearby k F M ↔ ∀ I ⊆ M \ ∅, 1 ≤ #I → #I ≤ 3 →
      nearby k (induced k F M I) I :=
  radius_iff size sub pk mx

theorem checkPrice (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (mx : ∀ R ⊆ F, packing 4 R → #R ≤ #M) (ds : D ⊆ M)
    (test : ∀ I ⊆ M \ D, 1 ≤ #I → #I ≤ 3 → nearby 4 (induced 4 F M I) I) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ #C ≤ 3 * #M + #D ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  four_bad size sub pk mx ds test

theorem checkStep (sub : M ⊆ F) (pk : packing k M) (mx : Maximum k F M)
    (hu : u ∈ M) (r : replacement k F M u p) :
    changeRow M u p ⊆ F ∧ packing k (changeRow M u p) ∧ Maximum k F (changeRow M u p) ∧
      #(changeRow M u p) = #M :=
  private_change sub pk mx hu r

theorem checkImplication (sub : M ⊆ F) (pk : packing k M)
    (mx : ∀ R ⊆ F, packing k R → #R ≤ #M) (test : nearby k F M) :
    passes k F M :=
  nearby_passes sub pk mx test

theorem checkSole [Nonempty α] (Y : Scene 4 F M) (P : Row α → Row α)
    (b : Big Y t P) (E : Duo Y t P) : ∀ i ∈ edges Y t P, i = E.edge :=
  sole b E

theorem checkTriangle [Nonempty α] (Y : Scene 4 F M)
    (x : TypeA Y u v) (y : TypeA Y u w) (n : v ≠ w)
    (a : Y.lost u w = Y.lost u v) :
    Seen 4 F M u v w (Y.lost u v) (Y.lost v u) ∧ Seen 4 F M u v w (Y.tip v) (Y.tip u) :=
  two_rows x y n a

theorem checkMixed [Nonempty α] (Y : Scene 4 F M) (e : Needed Y u v)
    (a : TypeA Y u w) (d : Y.lost u v ≠ Y.tip w) :
    (∀ p, TypeA Y u p → p = w) ∧ (∀ p, TypeB Y u p → p = v) ∧
      ∃ q, ∀ p, TypeB Y v p → p = u ∨ p = q :=
  e.mixed a d

theorem checkWitness [Nonempty α] (Y : Scene 4 F M) (e : Needed Y u v) (f : Needed Y u w)
    (a : TypeB Y u p) (d : Y.lost u p ≠ Y.lost u v) (m : Y.lost u w = Y.lost u v) :
    w = v :=
  e.same f a d m

theorem checkDegree [Nonempty α] (Y : Scene 4 F M) (z : Tight Y u) :
    #(neighbours Y u) ≤ 2 :=
  z.degree

theorem checkPayment [Nonempty α] (Y : Scene 4 F M) :
    ∃ C, Ask Y C ∧ ∀ u v, Needed Y u v → Y.lost u v ∈ C u ∨ Y.lost v u ∈ C v :=
  pay_all Y

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem lostTree : batch triangle (zoom 2 1 2 1) triangleTrees.tail = false := by
  decide +kernel

theorem prematureStop : batch triangle (zoom 2 1 2 1) (triangleTrees.set 6 .rows) = false := by
  decide +kernel

theorem missingGain : batch triangle (zoom 2 1 2 1)
    (triangleTrees.set 6 (.split ⟨0,78,2,139,1,false⟩
      [(89,(.split ⟨0,78,1,89,2,true⟩ [(71,.rows)]))])) = false := by
  decide +kernel

end PrivateCover.RankAudit
