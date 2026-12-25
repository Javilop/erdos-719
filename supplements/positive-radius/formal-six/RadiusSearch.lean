module

public import RadiusSix
public import UniqueApplication
import all PrivateDirections

/-! Increasing the contact count terminates after at most the square of the packing size steps, at a local certificate or a witnessed failure of uniqueness. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Submission
open Finset Full Full.Unique
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M N A B C H : Finset (Finset α)} {s t u v w p q V : Finset α}


def withinSix (F M N : Finset (Finset α)) : Prop :=
  N ⊆ F ∧ packing 4 N ∧ #N = #M ∧ #(M \ N) ≤ 6

def singlesSix (F M : Finset (Finset α)) : Prop :=
  ∀ N, withinSix F M N → ∀ u ∈ N, ∃! p, replacement 4 F N u p

/-- Each step checks uniqueness throughout the preceding neighbourhood
and strictly increases the number of ordered contacts. -/
inductive Ascent (F M : Finset (Finset α)) : ℕ → Finset (Finset α) → Prop
  | start : Ascent F M 0 M
  | step {k : ℕ} {R S : Finset (Finset α)} :
    Ascent F M k R → singlesSix F R → withinSix F R S →
    privateContacts F R < privateContacts F S → Ascent F M (k+1) S

variable {k : ℕ}

theorem Ascent.data (a : Ascent F M k N) (s : M ⊆ F) (p : packing 4 M) :
    N ⊆ F ∧ packing 4 N ∧ #N = #M ∧ privateContacts F M + k ≤ privateContacts F N := by
  induction a with
  | start => exact ⟨s,p,rfl,le_rfl⟩
  | step _ _ h g ih =>
    exact ⟨h.1,h.2.1,h.2.2.1.trans ih.2.2.1,Nat.succ_le_of_lt (lt_of_le_of_lt ih.2.2.2 g)⟩

theorem privateContacts_le (F M : Finset (Finset α)) : privateContacts F M ≤ #M * #M := by
  unfold privateContacts
  exact (card_le_card (filter_subset _ _)).trans (card_product _ _).le

theorem Ascent.length (a : Ascent F M k N) (s : M ⊆ F) (p : packing 4 M) :
    privateContacts F M + k ≤ #M * #M := by
  obtain ⟨_,_,e,b⟩ := a.data s p
  have g := b.trans (privateContacts_le F N)
  rwa [e] at g

def failedSix (F M : Finset (Finset α)) : Prop :=
  ∃ N, withinSix F M N ∧ ∃ u ∈ N, ¬∃! p, replacement 4 F N u p

theorem stop_or_increase (F M : Finset (Finset α)) :
    (radiusSix F M ∨ failedSix F M) ∨
    singlesSix F M ∧ ∃ N, withinSix F M N ∧ privateContacts F M < privateContacts F N := by
  by_cases g : singlesSix F M
  swap
  · unfold singlesSix at g
    push Not at g
    exact .inl (.inr g)
  by_cases h : ∃ N, withinSix F M N ∧ privateContacts F M < privateContacts F N
  · exact .inr ⟨g,h⟩
  refine .inl (.inl ?_)
  intro N s p e d
  exact ⟨g _ ⟨s,p,e,d⟩,le_of_not_gt (fun z => h ⟨_,⟨s,p,e,d⟩,z⟩)⟩

theorem ascent_finishes (s : M ⊆ F) (p : packing 4 M) :
    ∃ k N, Ascent F M k N ∧ privateContacts F M + k ≤ #M * #M ∧
      (radiusSix F N ∨ failedSix F N) := by
  have f : ∀ b : ℕ, ∀ {k N}, Ascent F M k N → #M * #M ≤ privateContacts F N + b →
      ∃ l A, Ascent F M l A ∧ (radiusSix F A ∨ failedSix F A) := by
    intro b
    induction b with
    | zero =>
      intro k N a d
      rcases stop_or_increase F N with z | ⟨g,S,h,l⟩
      · exact ⟨k,N,a,z⟩
      have e := (a.step g h l).data s p
      have f := privateContacts_le F S
      rw [e.2.2.1] at f
      omega
    | succ b ih =>
      intro k N a d
      rcases stop_or_increase F N with z | ⟨g,S,h,l⟩
      · exact ⟨k,N,a,z⟩
      exact ih (a.step g h l) (by omega)
  obtain ⟨k,N,a,j⟩ := f (#M * #M) .start (by omega)
  exact ⟨k,N,a,a.length s p,j⟩

/-- If all maximum packings have unique replacements, local ascent
from any one of them supplies the new hypothesis. -/
theorem exact_local (h : exactFamily F) : localFamily F := by
  obtain ⟨M,s,p,b⟩ := exists_packing F
  obtain ⟨k,N,a,_,r⟩ := ascent_finishes s p
  obtain ⟨i,j,e,_⟩ := a.data s p
  have m : ∀ R ⊆ F, packing 4 R → #R ≤ #N := fun _ g q => (b _ g q).trans e.ge
  refine ⟨h.1,N,i,j,m,r.resolve_right ?_⟩
  rintro ⟨T,⟨g,q,f,_⟩,u,l,n⟩
  exact n (h.2 T g q (fun _ x y => (m _ x y).trans f.ge) u l)

theorem local_extrema (test : localFamily F) :
    ∃ M ⊆ F, packing 4 M ∧ (∀ R ⊆ F, packing 4 R → #R ≤ #M) ∧ radiusSix F M ∧
    ∃ C ⊆ shadow F, coversByTriples F C ∧
      (∀ A, coversByTriples F A → #C ≤ #A) ∧ 3 * #C ≤ 5 * #M := by
  obtain ⟨a,M,s,p,m,t⟩ := test
  obtain ⟨C,f,b,l⟩ := four_unique_local a s p m t
  let S := (shadow F).powerset.filter (coversByTriples F)
  have h : ∀ A, coversByTriples F A → A ∩ shadow F ∈ S := fun _ g =>
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,shadow_restrict g⟩
  obtain ⟨A,i,j⟩ := exists_min_image S Finset.card ⟨_,h C ⟨f,l⟩⟩
  have q : ∀ B, coversByTriples F B → #A ≤ #B :=
    fun B g => (j _ (h B g)).trans (card_le_card inter_subset_left)
  exact ⟨M,s,p,m,t,A,mem_powerset.mp (mem_filter.mp i).1,(mem_filter.mp i).2,q,
    (Nat.mul_le_mul_left _ (q C ⟨f,l⟩)).trans b⟩

theorem tetrahedra_local (h : localFamily (tetrahedra V H)) :
    ∃ M ⊆ tetrahedra V H, packing 4 M ∧
      (∀ R ⊆ tetrahedra V H, packing 4 R → #R ≤ #M) ∧ radiusSix (tetrahedra V H) M ∧
      ∃ C ⊆ H, coversByTriples (tetrahedra V H) C ∧ 3 * #C ≤ 5 * #M := by
  obtain ⟨M,s,p,m,t,C,l,g,_,b⟩ := local_extrema h
  refine ⟨M,s,p,m,t,C,?_,g,b⟩
  intro x i
  obtain ⟨f,u,j,k⟩ := mem_shadow.mp (l i)
  exact (mem_tetrahedra.mp j).2.2 x k f

theorem decompose_local (h : H ⊆ V.powersetCard 3) (test : localFamily (tetrahedra V H)) :
    ∃ M ⊆ tetrahedra V H, packing 4 M ∧
      (∀ R ⊆ tetrahedra V H, packing 4 R → #R ≤ #M) ∧ radiusSix (tetrahedra V H) M ∧
      ∃ P, partitionsTriples V H P ∧ #P + 3 * #M = #H ∧
        3 * #P + 4 * #M ≤ 3 * turanThree V := by
  obtain ⟨M,s,p,m,t,C,_,g,b⟩ := tetrahedra_local test
  have y := deletion_bound h g
  have x := partition_count h s p
  exact ⟨M,s,p,m,t,_,packed_partition h s p,x,by omega⟩

end PrivateCover.Submission
