module

public import PositionSharpness
public import PositionEight
public import PositionPoint
public import PositionClauses
public import PositionObstruction

/-! Review signatures for expansion, sharpness, assignment, rotation and the exact obstruction count. The scripted controls preserve each proof line. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

variable {pick : Row α → Row α} {V : Row α} {G : Family α}

theorem checkMain (size : ∀ t ∈ F, #t = 4) (sub : A ⊆ F)
    (pair : ∀ g ∈ J, g.1 ∈ F ∧ g.2 ∈ F ∧ g.1 ≠ g.2 ∧ 3 ≤ #(g.1 ∩ g.2))
    (ss : ∀ r ∈ A, ∀ s ∈ A, r ≠ s → #(r ∩ s) ≤ 2)
    (sp : ∀ r ∈ A, ∀ g ∈ J, ∀ s ∈ ({g.1,g.2} : Family α), #(r ∩ s) ≤ 2)
    (pp : ∀ g ∈ J, ∀ h ∈ J, g ≠ h → ∀ r ∈ ({g.1,g.2} : Family α),
      ∀ s ∈ ({h.1,h.2} : Family α), #(r ∩ s) ≤ 2)
    (expansion : ∀ B ⊆ A, 5 * #B ≤ 2 * #(B.biUnion id)) :
    (∃ B ⊆ F, (∀ u ∈ B, ∀ v ∈ B, u ≠ v → #(u ∩ v) ≤ 2) ∧ #B = #A + #J + 1) ∨
    ∃ C : Family α, ((∀ q ∈ C, #q = 3) ∧ ∀ t ∈ F, ∃ q ∈ C, q ⊆ t) ∧ #C ≤ 3 * (#A + #J) :=
  expanded_alternative (F := F) (A := A) (J := J) ⟨size,sub,pair,ss,sp,pp⟩ expansion

theorem checkMark (o : Uniform A) (d : ∀ B ⊆ A, 5 * #B ≤ 2 * #(ground B)) :
    ∃ f, Marks A f ∧ ∀ t ∈ A, ∀ u ∈ A, t ≠ u → Disjoint (f t) u ∨ Disjoint (f u) t :=
  expansion_marks o d

theorem checkReduced (p : Input F A J) (d : ∀ B ⊆ A, Reduced B → 5 * #B ≤ 2 * #(ground B))
    (n : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  reduced_bound p d n

theorem checkHall (A : Family α) :
    (∃ f, Marks A f) ↔ ∀ B ⊆ A, 2 * #B ≤ #(ground B) :=
  disjoint_iff

theorem checkPoint (p : Input F A J) (h : ∀ t ∈ A, x ∈ t)
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B))
    (n : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  point_bound p h d n

theorem checkSharp (c : ℝ) (h : c < 5 / 2) :
    ∃ Y : Family ℕ, Uniform Y ∧ Sharp.DoubleUse Y ∧
      (∀ B ⊆ Y, c * (#B : ℝ) ≤ (#(ground B) : ℝ)) ∧ ¬Good Y :=
  Sharp.sharp_expansion c h

theorem checkSize (n : ℕ) :
    ∃ Y : Family ℕ, #Y = 6 + 2 * n ∧ Uniform Y ∧
      (∀ x ∈ ground Y, #(uses Y x) ≤ 2) ∧
      5 * #Y = 2 * #(ground Y) + 2 ∧
      (∀ B ⊆ Y, B ≠ Y → 5 * #B ≤ 2 * #(ground B)) ∧ ¬Good Y :=
  Sharp.sharp_even n

theorem checkFour (p : Input F A J) (b : #A = 4) (d : 9 ≤ #(ground A))
    (n : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  four_bound p b d n

theorem checkEight : ∃ Y : Family ℕ, Uniform Y ∧ #Y = 4 ∧ #(ground Y) = 8 ∧ ¬Good Y :=
  sharp_four

theorem checkAssign (p : Input F A J) (m : Marks A mark)
    (chosen : ∀ t, Waiting F A J mark t → pick t ∈ A ∧ Touch t (pick t))
    (agrees : ∀ t u, Waiting F A J mark t → Waiting F A J mark u →
      pick t = pick u → Touch t u ∨ ∃ g ∈ J,
        (Touch t g.1 ∧ Touch u g.2) ∨ (Touch t g.2 ∧ Touch u g.1)) :
    (∃ B ⊆ F, Packing B ∧ #B = #A + #J + 1) ∨ ∃ C, Covers F C ∧ #C ≤ 3 * (#A + #J) :=
  compatibility_alternative p m (pick := pick) ⟨chosen,agrees⟩

theorem checkErdos (h : G ⊆ V.powersetCard 3) (p : Input (tetrahedra V G) A J)
    (m : Marks A mark) (a : RowAssignment (tetrahedra V G) A J mark pick)
    (n : #A + #J = packingNumber (tetrahedra V G)) :
    ∃ C, ((∀ t ∈ C, t ⊆ V ∧ (#t = 3 ∨ #t = 4) ∧ t.powersetCard 3 ⊆ G) ∧
      ∀ q ∈ G, ∃! t, t ∈ C ∧ q ⊆ t) ∧ #C + 3 * packingNumber (tetrahedra V G) = #G ∧
      #C ≤ exThree V :=
  compatibility_decomposition h p m a n

theorem checkSAT (c : Choice α) (h : Lists F S P c) :
    (∃ f, Assignment F S P ∅ f) ↔ ∃ b, Solves F S P c b :=
  two_sat h

theorem checkRotate (o : Uniform A) (m : Marks A mark) :
    ∃ f, Marks A f ∧ A.biUnion f = A.biUnion mark ∧
      DegreeTwo (Mutual f) A ∧ ∀ B ⊆ A, B.Nonempty → HasLeaf (Mutual f) B :=
  path_marks o m

theorem checkDouble (o : Product F S P) :
    t ∈ both F S P ↔ t ∈ F ∧ Exceptional S P t :=
  both_iff o

theorem checkEnds (o : Product F S P) (p : Paths Reciprocal S) (d : Interval F S P B I) :
    #(vertices S B \ I) = 2 ∧ #B + 1 = #(vertices S B) :=
  d.ends o p

theorem checkIntervals (p : Input F A J) (m : Marks A mark) (n : #A + #J = packingNumber F) :
    (∃ f, RowAssignment F A J mark f) ↔ ∀ B, ¬Bad F (marked A mark) (foldAll J) B :=
  interval_rows p m n

theorem checkDelete (o : Product F S P) (s : Stable F S P) (a : R ⊆ both F S P) :
    (∃ f, Assignment F S P R f) ↔ ∀ B, Bad F S P B → ∃ t ∈ B, t ∈ R :=
  delete_iff o s a

theorem checkOptimum (o : Product F S P) (s : Stable F S P) :
    ∃ R ⊆ both F S P, #R = beta F S P ∧ ∃ f, Assignment F S P R f :=
  beta_deletion o s

theorem checkMinimum (o : Product F S P) (a : R ⊆ both F S P)
    (f : Row α → Part α) (d : Assignment F S P R f) : beta F S P ≤ #R :=
  beta_minimum o a d

theorem checkAttains (o : Product F S P) :
    ∃ C, Intervals F S P C ∧ #C = beta F S P :=
  beta_attained o

theorem checkMaximum (o : Product F S P) (C : Finset (Family α)) (h : Intervals F S P C) :
    #C ≤ beta F S P :=
  beta_maximum o h

theorem checkBound (p : Input F A J) (m : Marks A mark) (n : #A + #J = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F + beta F (marked A mark) (foldAll J) :=
  interval_bound p m n

theorem checkPrivate (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (n : #A = packingNumber F) (d : ∀ B ⊆ A, 2 * #B ≤ #(ground B))
    (h : ∀ t ∈ A, ∀ u ∈ A, Private F A t → Private F A u → t = u) :
    coverNumber F ≤ 3 * packingNumber F :=
  private_packing o m l n d h

theorem checkInsert (o : Product F S P) (p : Paths Reciprocal S)
    (n : #S + #P = packingNumber F) (h : Unrelated F S P) :
    coverNumber F ≤ 3 * packingNumber F :=
  unrelated_bound o p n h

end Representatives.Positions
