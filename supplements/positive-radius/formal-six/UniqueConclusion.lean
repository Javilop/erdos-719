module

public import UniqueAverage
import all PrivateDirections

/-! The sharp upper bound in Theorem 2 of Positive and unique private replacements. The public hypotheses use only finite families, membership, cardinalities and maximal cardinality. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Submission
open Finset Full Full.Unique
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M N A B C H : Finset (Finset α)} {s t u v w p q V : Finset α}


/-- Theorem 2, with a cover as witness. The uniqueness test quantifies over all maximum packings. -/
theorem four_unique (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (maximum : ∀ R ⊆ F, packing 4 R → #R ≤ #M)
    (test : ∀ N ⊆ F, packing 4 N → (∀ R ⊆ F, packing 4 R → #R ≤ #N) →
      ∀ u ∈ N, ∃! p, replacement 4 F N u p) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ 3 * #C ≤ 5 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t := by
  by_cases n : F.Nonempty
  swap
  · exact ⟨∅,by simp,by simp,fun _ e => False.elim (n ⟨_,e⟩)⟩
  obtain ⟨u,i⟩ := n
  obtain ⟨a,_⟩ := card_pos.mp (by rw [size _ i]; decide : 0 < #u)
  let : Nonempty α := ⟨a⟩
  have h₀ : Uniform F := ⟨size,test⟩
  have o : Opt F M := ⟨h₀.bounded _,sub,pk,maximum⟩
  obtain ⟨C,h,b,g⟩ := opt_cover o h₀
  exact ⟨C,fun x j => by have := h x j;omega,b,g⟩

def exactFamily (F : Finset (Finset α)) : Prop :=
  (∀ t ∈ F, #t = 4) ∧ ∀ N ⊆ F, packing 4 N → (∀ R ⊆ F, packing 4 R → #R ≤ #N) →
    ∀ u ∈ N, ∃! p, replacement 4 F N u p

def coversByTriples (F C : Finset (Finset α)) : Prop :=
  (∀ a ∈ C, #a = 3) ∧ ∀ t ∈ F, ∃ a ∈ C, a ⊆ t

def shadow (F : Finset (Finset α)) := F.biUnion (powersetCard 3)

def tetrahedra (V : Finset α) (H : Finset (Finset α)) :=
  (V.powersetCard 4).filter fun t => t.powersetCard 3 ⊆ H

theorem mem_shadow :
    u ∈ shadow F ↔ #u = 3 ∧ ∃ t ∈ F, u ⊆ t := by
  simp only [shadow,mem_biUnion,mem_powersetCard]
  grind only

theorem mem_tetrahedra :
    t ∈ tetrahedra V H ↔ t ⊆ V ∧ #t = 4 ∧ ∀ a ⊆ t, #a = 3 → a ∈ H := by
  simp only [tetrahedra,mem_filter,mem_powersetCard,subset_iff]
  grind only

theorem shadow_restrict (g : coversByTriples F A) :
    coversByTriples F (A ∩ shadow F) := by
  refine ⟨fun _ h => g.1 _ (mem_inter.mp h).1,?_⟩
  intro t i
  obtain ⟨a,j,k⟩ := g.2 t i
  exact ⟨a,mem_inter.mpr ⟨j,mem_shadow.mpr ⟨g.1 _ j,t,i,k⟩⟩,k⟩

theorem exists_packing (F : Finset (Finset α)) :
    ∃ M ⊆ F, packing 4 M ∧ ∀ R ⊆ F, packing 4 R → #R ≤ #M := by
  let S := F.powerset.filter (packing 4)
  have e : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [packing]⟩⟩
  obtain ⟨M,h,p⟩ := exists_max_image S Finset.card e
  obtain ⟨s,t⟩ := mem_filter.mp h
  exact ⟨M,mem_powerset.mp s,t,fun R i j => p R (mem_filter.mpr ⟨mem_powerset.mpr i,j⟩)⟩

/-- The same result with the two extrema exhibited and the cover restricted to the shadow. -/
theorem four_extrema (test : exactFamily F) :
    ∃ M ⊆ F, packing 4 M ∧ (∀ R ⊆ F, packing 4 R → #R ≤ #M) ∧
    ∃ C ⊆ shadow F, coversByTriples F C ∧
      (∀ A, coversByTriples F A → #C ≤ #A) ∧ 3 * #C ≤ 5 * #M := by
  obtain ⟨M,s,p,m⟩ := exists_packing F
  obtain ⟨C,f,b,l⟩ := four_unique test.1 s p m test.2
  let S := (shadow F).powerset.filter (coversByTriples F)
  have h : ∀ A, coversByTriples F A → A ∩ shadow F ∈ S := fun _ g =>
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,shadow_restrict g⟩
  obtain ⟨A,i,j⟩ := exists_min_image S Finset.card ⟨_,h C ⟨f,l⟩⟩
  have q : ∀ B, coversByTriples F B → #A ≤ #B :=
    fun B g => (j _ (h B g)).trans (card_le_card inter_subset_left)
  exact ⟨M,s,p,m,A,mem_powerset.mp (mem_filter.mp i).1,(mem_filter.mp i).2,q,
    (Nat.mul_le_mul_left _ (q C ⟨f,l⟩)).trans b⟩

theorem tetrahedra_unique (test : exactFamily (tetrahedra V H)) :
    ∃ M ⊆ tetrahedra V H, packing 4 M ∧
      (∀ R ⊆ tetrahedra V H, packing 4 R → #R ≤ #M) ∧
    ∃ C ⊆ H, coversByTriples (tetrahedra V H) C ∧ 3 * #C ≤ 5 * #M := by
  obtain ⟨M,s,p,m,C,l,g,_,b⟩ := four_extrema test
  refine ⟨M,s,p,m,C,?_,g,b⟩
  intro x i
  obtain ⟨f,t,j,k⟩ := mem_shadow.mp (l i)
  exact (mem_tetrahedra.mp j).2.2 x k f

end PrivateCover.Submission
