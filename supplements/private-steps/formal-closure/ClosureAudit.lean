module

public import Statements
import all PrivateDirections

/-!
Independent signatures for the theorem statements, hypotheses and main intermediate steps.
The verification script also checks that changing individual parts breaks these terms.
-/

@[expose] public section
noncomputable section
namespace PrivateCover.Audit
open Finset Full Submission
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
variable {F M I D : Finset (Finset α)} {u v w p t : Finset α}

theorem checkGlobal (rank : k = 3 ∨ 5 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (mx : ∀ R ⊆ F, packing k R → #R ≤ #M) (test : passes k F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a + 1 = k) ∧ #C ≤ (k - 1) * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  global_bound rank size sub pk mx test

theorem checkLocal (rank : k = 3 ∨ 5 ≤ k)
    (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (mx : ∀ R ⊆ F, packing k R → #R ≤ #M) (ds : D ⊆ M)
    (positive : ∀ u ∈ M \ D, ∃ p, replacement k F M u p) (test : triples k F M D) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a + 1 = k) ∧ #C ≤ (k - 1) * #M + #D ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  local_bound rank size sub pk mx ds positive test

theorem checkPairs (size : ∀ u ∈ F, #u = 3) (sub : M ⊆ F) (pk : Packing 3 M)
    (mx : Maximum 3 F M) (test : Tested 3 F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 2) ∧ #C ≤ 2 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  pairs_cover_triples size sub pk mx test

theorem checkMove (h : replacement k F M u p) :
    p ∈ F ∧ p ∉ M ∧ k ≤ #(u ∩ p) + 1 ∧ ∀ v ∈ M, v ≠ u → #(p ∩ v) + 2 ≤ k :=
  h

theorem checkSteps (h : passes k F M) :
    nonemptyLists k F M ∧ ∀ u ∈ M, ∀ p, replacement k F M u p →
    nonemptyLists k F (insert p (M.erase u)) ∧ ∀ v ∈ insert p (M.erase u), ∀ q,
    replacement k F (insert p (M.erase u)) v q →
    nonemptyLists k F (insert q ((insert p (M.erase u)).erase v)) :=
  h

theorem checkTriple (h : triples k F M D) :
    ∀ x ∈ M \ D, ∀ y ∈ M \ D, ∀ z ∈ M \ D, x ≠ y → x ≠ z → y ≠ z →
    adjacent k F M x y → adjacent k F M x z →
    (single k F M x ∨ single k F M y ∨ single k F M z) →
    passes k (induced k F M {x,y,z}) {x,y,z} :=
  h

theorem checkFamily (h : t ∈ induced k F M I) :
    t ∈ F ∧ ∀ z ∈ M \ I, #(t ∩ z) + 2 ≤ k :=
  mem_filter.mp h

theorem checkLink (h : adjacent k F M u v) :
    ∃ p q, replacement k F M u p ∧ replacement k F M v q ∧ k ≤ #(p ∩ q) + 1 :=
  h

theorem checkSingle (h : single k F M u) :
    ∃ p, replacement k F M u p ∧ ∀ q, replacement k F M u q → q = p :=
  h

theorem checkFreezing (size : ∀ t ∈ F, #t = k) (s : D ⊆ M) (j : u ∈ M \ D) :
    Private k (remaining k F D) (M \ D) u p ↔ Private k F M u p :=
  private_after size s j

theorem checkSelection [Nonempty α] (h : Frame k F M) (m : Target F M t) (b : Provision k F M t) :
    (∃ v, Special k F M t v) ∨ ∃ u v o, Request k F M t u v o :=
  h.selection m b

theorem checkRich [Nonempty α] (h : Frame k F M) :
    ∃ C, RichBill k F M C :=
  h.rich_cover

theorem checkLarge [Nonempty α] (h : Frame k F M) (b : 5 ≤ k) :
    ∃ C, Faces k C ∧ #C ≤ #M * (k - 1) ∧ ∀ t ∈ F, Hits C t :=
  h.high_cover b

theorem checkSmall [Nonempty α] (Y : Scene 3 F M) (A : Finset (Row α)) :
    ∃ act, Three.Policy Y A act :=
  Three.assignment Y A

theorem checkWidth [Nonempty α] (Y : Scene k F M) (b : 5 ≤ k) :
    ∀ s P, Pending Y s P → Wide Y s P → False :=
  Y.width b

open Full.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- Deleting a certificate cannot silently shorten the enumeration. -/
theorem missingTree : batch aa (zoom 2 1 2 1) treesAA.tail = false := by
  decide +kernel

/-- The first A/B split has live branches. Closing it immediately fails. -/
theorem falseLeaf : batch ab (zoom 2 1 1 2) (treesAB.set 0 .rows) = false := by
  decide +kernel

/-- The first A/B split needs both gains. -/
theorem omittedGain : batch ab (zoom 2 1 1 2)
    (treesAB.set 0 (.split ⟨0,46,1,51,2,false⟩
      [(141,(.split ⟨1,58,0,45,2,false⟩ []))])) = false := by
  decide +kernel

/-- The first book/A split cannot justify an augmentation with a repeated row. -/
theorem duplicateRow : testA true
    (proofBookA.set 0 (.split ⟨1,782,2,403,0,false⟩
      [(143,.pack [406,496,143,782,406]),(653,.pack [434,472,653,782,395])])) = false := by
  decide +kernel

/-- Replacing the first tested position index with one outside the board fails. -/
theorem invalidIndex : testA true
    (proofBookA.set 0 (.split ⟨9,782,2,403,0,false⟩
      [(143,.pack [406,496,143,782,409]),(653,.pack [434,472,653,782,395])])) = false := by
  decide +kernel

end PrivateCover.Audit
