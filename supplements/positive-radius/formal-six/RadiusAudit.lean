module

public import RadiusConsequence
public import UniqueAudit
import all PrivateDirections

/-! Exact interfaces for the radius-six improvement, with short-witness controls. -/

@[expose] public section
noncomputable section
namespace PrivateCover.RadiusAudit
open Finset Submission Full Full.Unique
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {F M I H : Finset (Finset α)}
  {V t : Finset α} {Y : Scene 4 F M} {B : Finset (Piece α)} {S : Piece α → Roster α}

theorem checkSix (size : ∀ t ∈ F, #t = 4) (sub : M ⊆ F)
    (pk : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → #(u ∩ v) + 2 ≤ 4)
    (mx : ∀ Q ⊆ F, packing 4 Q → #Q ≤ #M)
    (test : ∀ N ⊆ F, packing 4 N → #N = #M → #(M \ N) ≤ 6 →
      (∀ u ∈ N, ∃! p, p ∈ F ∧ p ∉ N ∧ 4 ≤ #(u ∩ p) + 1 ∧
        ∀ v ∈ N, v ≠ u → #(p ∩ v) + 2 ≤ 4) ∧ privateContacts F N ≤ privateContacts F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ 3 * #C ≤ 5 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  four_unique_local size sub pk mx test

theorem checkContacts (F M : Finset (Finset α)) :
    privateContacts F M = #((M ×ˢ M).filter fun z =>
      ∃ p q, replacement 4 F M z.1 p ∧ replacement 4 F M z.2 q ∧ 4 ≤ #(p ∩ q) + 1) :=
  privateContacts_def F M

theorem checkChanges [Nonempty α] (d : Division Y M B) (o : Best Y)
    (a : #t = 4) (i : I ∈ B) (l : #(I \ rows (S I)) ≤ 2) (m : 2 ≤ #(marks Y I t))
    (h : ∀ C ∈ B, I ≠ C → #(C \ rows (S C)) ≤ 2 * #(marks Y C t)) :
    #(M \ rows (B.biUnion S)) ≤ 6 :=
  within_six d o a i l m h

theorem checkArbitrary (test : exactFamily F) :
    (∀ t ∈ F, #t = 4) ∧ ∃ M ⊆ F, packing 4 M ∧ (∀ Q ⊆ F, packing 4 Q → #Q ≤ #M) ∧
      radiusSix F M :=
  exact_local test

theorem checkAscent (s : M ⊆ F) (p : packing 4 M) :
    ∃ k N, Ascent F M k N ∧ privateContacts F M + k ≤ #M * #M ∧
      (radiusSix F N ∨ ∃ A, withinSix F N A ∧ ∃ u ∈ A, ¬∃! p, replacement 4 F A u p) :=
  ascent_finishes s p

theorem checkLocalPieces (h : H ⊆ V.powersetCard 3) (test : localFamily (tetrahedra V H)) :
    ∃ M ⊆ tetrahedra V H, packing 4 M ∧
      (∀ Q ⊆ tetrahedra V H, packing 4 Q → #Q ≤ #M) ∧ radiusSix (tetrahedra V H) M ∧
      ∃ P, partitionsTriples V H P ∧ #P + 3 * #M = #H ∧
        3 * #P + 4 * #M ≤ 3 * turanThree V :=
  decompose_local h test

theorem checkAlternative (h : H ⊆ V.powersetCard 3)
    (s : M ⊆ tetrahedra V H) (p : packing 4 M)
    (b : ∀ R ⊆ tetrahedra V H, packing 4 R → #R ≤ #M) :
    (∃ P, partitionsTriples V H P ∧ #P + 3 * #M = #H ∧
      3 * #P + 4 * #M ≤ 3 * turanThree V) ∨
    ∃ k N, Ascent (tetrahedra V H) M k N ∧
      privateContacts (tetrahedra V H) M + k ≤ #M * #M ∧ failedSix (tetrahedra V H) N :=
  decomposition_alternative h s p b

theorem checkLocalSharp (n : ℕ) :
    ∃ F : Finset (Finset (Fin n × Fin 7)),
      #F = n * 12 ∧ #(shadow F) = n * 26 ∧ tetrahedra univ (shadow F) = F ∧
      (∀ u ∈ F, #u = 4) ∧ ∃ M ⊆ F, packing 4 M ∧ (∀ R ⊆ F, packing 4 R → #R ≤ #M) ∧
      radiusSix F M ∧ #M = n * 3 ∧ ∃ C ⊆ shadow F, coversByTriples F C ∧
      (∀ A, coversByTriples F A → #C ≤ #A) ∧ #C = n * 5 :=
  local_sharp n

theorem checkSeparation (n : ℕ) :
    ∃ F : Finset (Finset (Fin (n+7) × Bool)),
      #F = (n+7) * 3 ∧ tetrahedra univ (shadow F) = F ∧ localFamily F ∧ ¬exactFamily F ∧
      (∃ C, coversByTriples F C ∧ #C = n+7 ∧ ∀ A, coversByTriples F A → #C ≤ #A) ∧
      ∃ M ⊆ F, packing 4 M ∧ #M = n+7 ∧ (∀ R ⊆ F, packing 4 R → #R ≤ #M) ∧
        (∀ N ⊆ F, packing 4 N → #N = #M → #(M \ N) < n+7 →
          (∀ t ∈ N, ∃! u, replacement 4 F N t u) ∧ privateContacts F N = privateContacts F M) ∧
        ∃ B ⊆ F, packing 4 B ∧ #B = #M ∧ #(M \ B) = n+7 ∧
          ∀ t ∈ B, ¬∃ u, replacement 4 F B t u :=
  Cycle.strict_separation n

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem rejectLongAvoidance :
    short path3 [(30,54),(57,51),(85,116)] = false := by
  decide +kernel

theorem rejectUnmarked :
    twoMarks path3 28 = false := by
  decide +kernel

theorem rejectPathTruncation :
    priceCheck {path3 with states := path3.states.take 5} [] [19,21,22,56,84] 0 = false := by
  decide +kernel

theorem rejectTriangleTruncation :
    priceCheck {aTriangle with states := aTriangle.states.take 10} [] [11,19,25,26] 0 = false := by
  decide +kernel

theorem rejectLinks (n : ℕ) : ¬radiusSix (Cycle.family n) (Cycle.links n) := by
  intro t
  obtain ⟨p,h,_⟩ := (t (Cycle.links n) (Cycle.chosen_sub _) (Cycle.packed_links n) rfl (by simp)).1
    _ (Cycle.chosen_mem _ 0)
  exact Cycle.no_private n _ p h

end PrivateCover.RadiusAudit
