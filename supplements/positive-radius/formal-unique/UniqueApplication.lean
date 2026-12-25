module

public import UniquePartition
import all PrivateDirections

/-! Section 10, including the strengthened bound for a triple system with universal uniqueness. The extremal number is the maximum on the same vertex set. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Submission
open Finset Full Full.Unique
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M N A B C H : Finset (Finset α)} {s t u v w p q V : Finset α}


def admissible (V : Finset α) :=
  (V.powersetCard 3).powerset.filter fun D => tetrahedra V D = ∅

theorem admissible_nonempty (V : Finset α) : (admissible V).Nonempty := by
  refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
  apply eq_empty_of_forall_notMem
  intro t i
  obtain ⟨_,j,k⟩ := mem_tetrahedra.mp i
  obtain ⟨a,l⟩ := card_pos.mp (by omega : 0 < #t)
  have f := card_erase_add_one l
  exact notMem_empty _ (k _ (erase_subset a t) (by omega))

def extremal (V : Finset α) :=
  (exists_max_image (admissible V) Finset.card (admissible_nonempty V)).choose

def turanThree (V : Finset α) := #(extremal V)

theorem extremal_spec (V : Finset α) :
    extremal V ⊆ V.powersetCard 3 ∧ tetrahedra V (extremal V) = ∅ ∧
    ∀ D ⊆ V.powersetCard 3, tetrahedra V D = ∅ → #D ≤ turanThree V := by
  have g := (exists_max_image (admissible V) Finset.card (admissible_nonempty V)).choose_spec
  obtain ⟨s,t⟩ := mem_filter.mp g.1
  exact ⟨mem_powerset.mp s,t,fun D a b => g.2 D (mem_filter.mpr ⟨mem_powerset.mpr a,b⟩)⟩

theorem deleting_cover (g : coversByTriples (tetrahedra V H) C) :
    tetrahedra V (H \ C) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t i
  obtain ⟨s,m,k⟩ := mem_tetrahedra.mp i
  have x : t ∈ tetrahedra V H := mem_tetrahedra.mpr
    ⟨s,m,fun _ p q => (mem_sdiff.mp (k _ p q)).1⟩
  obtain ⟨a,j,l⟩ := g.2 t x
  exact (mem_sdiff.mp (k _ l (g.1 _ j))).2 j

theorem deletion_bound (h : H ⊆ V.powersetCard 3)
    (g : coversByTriples (tetrahedra V H) C) :
    #H ≤ turanThree V + #C := by
  have x := (extremal_spec V).2.2 (H \ C) (Subset.trans sdiff_subset h) (deleting_cover g)
  have y := card_sdiff_add_card_inter H C
  have z : #(H ∩ C) ≤ #C := card_le_card inter_subset_right
  omega

theorem decompose_radius (h : H ⊆ V.powersetCard 3)
    (s : M ⊆ tetrahedra V H) (p : packing 4 M)
    (m : ∀ R ⊆ tetrahedra V H, packing 4 R → #R ≤ #M) (t : nearby 4 (tetrahedra V H) M) :
    ∃ P, partitionsTriples V H P ∧ #P + 3 * #M = #H ∧ #P ≤ turanThree V := by
  obtain ⟨C,j,b,k⟩ := four_radius (fun _ x => (mem_tetrahedra.mp x).2.1) s p m t
  have y := deletion_bound h (C := C) ⟨j,k⟩
  have x := partition_count h s p
  exact ⟨_,packed_partition h s p,x,by omega⟩

theorem decompose_unique (h : H ⊆ V.powersetCard 3) (test : exactFamily (tetrahedra V H)) :
    ∃ M ⊆ tetrahedra V H, packing 4 M ∧
      (∀ R ⊆ tetrahedra V H, packing 4 R → #R ≤ #M) ∧
      ∃ P, partitionsTriples V H P ∧ #P + 3 * #M = #H ∧
        3 * #P + 4 * #M ≤ 3 * turanThree V := by
  obtain ⟨M,s,p,m,C,_,g,b⟩ := tetrahedra_unique test
  have y := deletion_bound h g
  have x := partition_count h s p
  exact ⟨M,s,p,m,_,packed_partition h s p,x,by omega⟩

end PrivateCover.Submission
