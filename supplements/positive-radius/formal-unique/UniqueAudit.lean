module

public import UniqueApplication
public import FourAudit
import all PrivateDirections

/-! Public interfaces for the unique-replacement theorem, exact examples and application, followed by intentionally invalid certificates. -/

@[expose] public section
noncomputable section
namespace PrivateCover.UniqueAudit
open Finset Submission Full Full.Unique Equality
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {F M I J A H : Finset (Finset α)}
  {u v w p q V L D E : Finset α} {Y : Scene 4 F M} {B : Finset (Piece α)}
  {s r : Roster α} {X : Full.Finite.Chart α} {T : Full.Finite.Board}
  {R : Sheet} {G : Pose} {W : List ℕ} {m : ℕ} {z : Cert} {goal : List (List ℕ)}
  {Ω : Finset (α → ℕ)} {a : α}

theorem checkUnique (size : ∀ t ∈ F, #t = 4) (sub : M ⊆ F)
    (pk : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → #(u ∩ v) + 2 ≤ 4)
    (mx : ∀ Q ⊆ F, packing 4 Q → #Q ≤ #M)
    (test : ∀ N ⊆ F, packing 4 N → (∀ P ⊆ F, packing 4 P → #P ≤ #N) →
      ∀ u ∈ N, ∃! p, p ∈ F ∧ p ∉ N ∧ 4 ≤ #(u ∩ p) + 1 ∧
        ∀ v ∈ N, v ≠ u → #(p ∩ v) + 2 ≤ 4) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ 3 * #C ≤ 5 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  four_unique size sub pk mx test

theorem checkExtrema (test : exactFamily F) :
    ∃ M ⊆ F, packing 4 M ∧ (∀ Q ⊆ F, packing 4 Q → #Q ≤ #M) ∧
    ∃ C ⊆ shadow F, coversByTriples F C ∧
      (∀ A, coversByTriples F A → #C ≤ #A) ∧ 3 * #C ≤ 5 * #M :=
  four_extrema test

theorem checkTetra (test : exactFamily (tetrahedra V H)) :
    ∃ M ⊆ tetrahedra V H, packing 4 M ∧
      (∀ Q ⊆ tetrahedra V H, packing 4 Q → #Q ≤ #M) ∧
    ∃ C ⊆ H, coversByTriples (tetrahedra V H) C ∧ 3 * #C ≤ 5 * #M :=
  tetrahedra_unique test

theorem checkTwo (x : Extends F I u) (h : Uniform F) (s : I ⊆ F)
    (b : packing 4 I) (mx : ∀ Q ⊆ F, packing 4 Q → #Q ≤ #I + 1) :
    ∃ p, p ≠ u ∧ Extends F I p ∧ ∀ q, q ≠ u → Extends F I q → q = p :=
  x.singleton h s b mx

theorem checkTree (o : Opt F M) (h : Full.Finite.Base 4 F M X T)
    (g : Full.Unique.check T goal z = true) :
    Full.Finite.Outcome 4 F M X T goal :=
  Full.Unique.sound o h g

theorem checkSheet (h : Trusted Y X R) (k : accepted R = true)
    (f : priceCheck R G W m = true) :
    Price Y (group X R) (roster X G) m :=
  price_from_masks h k f

theorem checkDivision [Nonempty α] (o : Opt F M) (Y : Scene 4 F M) :
    ∃ B, Division Y M B :=
  division o Y

theorem checkMixed [Nonempty α] (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w) :
    Y.lost u w = Y.tip v ∧ Y.drop w = Y.lost v u :=
  mixed o x y

theorem checkCross [Nonempty α] (d : Division Y M B) (o : Best Y) (i : I ∈ B) (j : J ∈ B)
    (n : I ≠ J) (x : Available Y I s) (y : Available Y J r)
    (b : Uses s p) (c : Uses r q) : #(p ∩ q) + 2 ≤ 4 :=
  pairwise_choices d o i j n x y b c

theorem checkDeal [Nonempty α] (o : Opt F M) (s : I ⊆ M) (x : Shape4 Y I) :
    HasDeal Y I :=
  local_deal o s x

theorem checkLarge [Nonempty α] (o : Opt F M) (s : I ⊆ M)
    (n : 3 ≤ #I) (e : CliqueB Y I) : HasDeal Y I :=
  from_many o s n e

theorem checkOrders (o : Orders V Ω) (i : a ∈ V) (j : L ⊆ V) (n : a ∉ L)
    (m : #L = 2) : 3 * ∑ φ ∈ Ω, occurs (First φ a L) = #Ω :=
  o.third i j n m

theorem checkLast (o : Orders V Ω) (i : D ⊆ V) (j : L ⊆ V) (k : E ⊆ V)
    (n : Twin (D,L)) (m : Twin (E,L)) (s : Disjoint D E) :
    3 * ∑ φ ∈ Ω, occurs (Earlier φ D L ∧ Earlier φ E L) ≤ #Ω :=
  o.last i j k n m s

theorem checkTwelve :
    #twelve = 12 ∧ #(shadow twelve) = 26 ∧ tetrahedra univ (shadow twelve) = twelve ∧
    exactFamily twelve ∧
    (∃ M ⊆ twelve, packing 4 M ∧ #M = 3) ∧
    (∀ N ⊆ twelve, packing 4 N → #N ≤ 3) ∧
    (∃ A, coversByTriples twelve A ∧ #A = 5) ∧
    (∀ B, coversByTriples twelve B → 5 ≤ #B) :=
  sharp_twelve

theorem checkMixedExample :
    #fourteen = 14 ∧ exactFamily fourteen ∧
    (∃ M ⊆ fourteen, packing 4 M ∧ #M = 3) ∧
    (∀ N ⊆ fourteen, packing 4 N → #N ≤ 3) ∧
    (∃ A, coversByTriples fourteen A ∧ #A = 5) ∧
    (∀ B, coversByTriples fourteen B → 5 ≤ #B) :=
  sharp_fourteen

theorem checkCopies (n : ℕ) :
    ∃ F : Finset (Finset (Fin n × Fin 7)), #F = n * 12 ∧ #(shadow F) = n * 26 ∧
      tetrahedra univ (shadow F) = F ∧ tight F n :=
  sharp_induced_copies n

theorem checkUnbounded (m : ℕ) :
    ∃ n ≥ m, ∃ F : Finset (Finset (Fin n × Fin 7)), tetrahedra univ (shadow F) = F ∧
    exactFamily F ∧ ∃ M ⊆ F, packing 4 M ∧ m ≤ #M ∧
      (∀ Q ⊆ F, packing 4 Q → #Q ≤ #M) ∧
      ∃ C, coversByTriples F C ∧ (∀ A, coversByTriples F A → #C ≤ #A) ∧
      3 * #C = 5 * #M :=
  arbitrarily_large m

theorem checkRadiusPieces (h : H ⊆ V.powersetCard 3)
    (s : M ⊆ tetrahedra V H) (p : packing 4 M)
    (m : ∀ Q ⊆ tetrahedra V H, packing 4 Q → #Q ≤ #M) (t : nearby 4 (tetrahedra V H) M) :
    ∃ P, partitionsTriples V H P ∧ #P + 3 * #M = #H ∧ #P ≤ turanThree V :=
  decompose_radius h s p m t

theorem checkPieces (h : H ⊆ V.powersetCard 3) (test : exactFamily (tetrahedra V H)) :
    ∃ M ⊆ tetrahedra V H, packing 4 M ∧
      (∀ Q ⊆ tetrahedra V H, packing 4 Q → #Q ≤ #M) ∧
      ∃ P, partitionsTriples V H P ∧ #P + 3 * #M = #H ∧
        3 * #P + 4 * #M ≤ 3 * turanThree V :=
  decompose_unique h test

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem rejectMissingBranch :
    Full.Unique.check pairABoard pairAGoals (.step [30] 51 [(53,.goal)]) = false := by
  decide +kernel

theorem rejectEmptyGoal :
    Full.Unique.check pairBBoard [] pairBTree = false := by
  decide +kernel

theorem rejectInventedGoal :
    Full.Unique.check mixedBoard [[65535]] mixedTree = false := by
  decide +kernel

theorem rejectEarlyGoal :
    Full.Unique.check threeABoard threeAGoals .goal = false := by
  decide +kernel

theorem rejectDuplicateOption :
    accepted {single1 with states := [[(30,30)]]} = false := by
  decide +kernel

theorem rejectDuplicateOwner :
    accepted {aCycle with states := [[(29,53),(29,53)]]} = false := by
  decide +kernel

theorem rejectUnreachable :
    accepted {aGrid with states := [[(23,30),(57,58)]]} = false := by
  decide +kernel

theorem rejectMissingFace :
    priceCheck path3 [] [19,21,22,56] 0 = false := by
  decide +kernel

theorem rejectUnderpayment :
    priceCheck aTriangle [] [11,19,25] 0 = false := by
  decide +kernel

theorem rejectMissingRequest :
    priceCheck single1 [(12,3),(20,3)] [28] 2 = false := by
  decide +kernel

theorem rejectCredit :
    priceCheck bGrid [(24,3),(24,65),(24,66)] [28,56] 5 = false := by
  decide +kernel

theorem rejectCycleNoException :
    priceCheck bCycle [] [28,56,88] 1 = false := by
  decide +kernel

end PrivateCover.UniqueAudit
