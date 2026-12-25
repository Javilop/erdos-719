module

public import CycleSeparation
import all PrivateDirections

/-! Sharpness for the local theorem and an explicit alternative when the stronger decomposition estimate fails. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Submission
open Finset Full Full.Unique
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M N A B C H : Finset (Finset α)} {s t u v w p q V : Finset α}


theorem local_sharp (n : ℕ) :
    ∃ F : Finset (Finset (Fin n × Fin 7)),
      #F = n * 12 ∧ #(shadow F) = n * 26 ∧ tetrahedra univ (shadow F) = F ∧
      (∀ u ∈ F, #u = 4) ∧ ∃ M ⊆ F, packing 4 M ∧ (∀ R ⊆ F, packing 4 R → #R ≤ #M) ∧
      radiusSix F M ∧ #M = n * 3 ∧ ∃ C ⊆ shadow F, coversByTriples F C ∧
      (∀ A, coversByTriples F A → #C ≤ #A) ∧ #C = n * 5 := by
  obtain ⟨F,z,y,h,t,⟨N,i,p,q⟩,l,_,s⟩ := Equality.sharp_induced_copies n
  obtain ⟨M,a,b,c,d,C,e,f,g,r⟩ := local_extrema (exact_local t)
  have m := Nat.le_antisymm (l _ a b) (q.ge.trans (c _ i p))
  have k := s C f
  rw [m] at r
  exact ⟨F,z,y,h,t.1,M,a,b,c,d,m,C,e,f,g,by omega⟩

/-- Starting at a prescribed maximum, either one can exhibit the asserted
cover or a chain of strictly improving steps reaches a failure of uniqueness. -/
theorem local_alternative (size : ∀ t ∈ F, #t = 4)
    (s : M ⊆ F) (p : packing 4 M) (b : ∀ R ⊆ F, packing 4 R → #R ≤ #M) :
    (∃ C, coversByTriples F C ∧ 3 * #C ≤ 5 * #M) ∨
    ∃ k N, Ascent F M k N ∧ privateContacts F M + k ≤ #M * #M ∧ failedSix F N := by
  obtain ⟨k,N,a,l,h⟩ := ascent_finishes s p
  rcases h with t | t
  · obtain ⟨i,j,e,_⟩ := a.data s p
    have m : ∀ R ⊆ F, packing 4 R → #R ≤ #N := fun _ g q => (b _ g q).trans e.ge
    obtain ⟨C,x,y,z⟩ := four_unique_local size i j m t
    rw [e] at y
    exact .inl ⟨C,⟨x,z⟩,y⟩
  exact .inr ⟨k,N,a,l,t⟩

theorem decomposition_alternative (h : H ⊆ V.powersetCard 3)
    (s : M ⊆ tetrahedra V H) (p : packing 4 M)
    (b : ∀ R ⊆ tetrahedra V H, packing 4 R → #R ≤ #M) :
    (∃ P, partitionsTriples V H P ∧ #P + 3 * #M = #H ∧
      3 * #P + 4 * #M ≤ 3 * turanThree V) ∨
    ∃ k N, Ascent (tetrahedra V H) M k N ∧
      privateContacts (tetrahedra V H) M + k ≤ #M * #M ∧ failedSix (tetrahedra V H) N := by
  rcases local_alternative (fun _ x => (mem_tetrahedra.mp x).2.1) s p b with ⟨C,g,a⟩ | l
  · have y := deletion_bound h g
    have x := partition_count h s p
    exact .inl ⟨_,packed_partition h s p,x,by omega⟩
  exact .inr l

end PrivateCover.Submission
