module

public import UniqueReplacement
import all PrivateDirections

/-! Both equality examples use the same definitions as the upper bound. In particular the twelve rows are exactly all tetrahedra of their own shadow. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Equality
open Finset Submission PrivateReplacements.Sharp
open scoped Classical
set_option autoImplicit false

variable {F A B M N H : Finset (Finset (Fin 7))} {s t u v w p q : Finset (Fin 7)}
  {L : List (BitVec 7)} {x y z a b c d : BitVec 7}


theorem certified_induced : Certified Induced.F := by
  obtain ⟨n,_,h⟩ := Induced.rows_correct
  refine ⟨n,?_,Induced.all_pairs,⟨_,_,_,Induced.witness⟩,Induced.lower⟩
  intro r i
  have g := List.all_eq_true.mp h r i
  simp only [Bool.and_eq_true,beq_iff_eq] at g
  exact g.1.1

theorem certified_mixed : Certified Mixed.F := by
  obtain ⟨n,_,h⟩ := Mixed.rows_correct
  refine ⟨n,?_,Mixed.all_pairs,⟨_,_,_,Mixed.witness⟩,Mixed.lower⟩
  intro r i
  have g := List.all_eq_true.mp h r i
  simp only [Bool.and_eq_true,beq_iff_eq] at g
  exact g.1.1

def twelve := family Induced.F
def fourteen := family Mixed.F

theorem size_twelve : #twelve = 12 :=
  (family_size certified_induced.nodup).trans Induced.rows_correct.2.1

theorem size_fourteen : #fourteen = 14 :=
  (family_size certified_mixed.nodup).trans Mixed.rows_correct.2.1

theorem rows_shadow : shadow twelve = family Induced.H := by
  ext s
  rw [mem_shadow,mem_family]
  constructor
  · rintro ⟨d,t,j,k⟩
    obtain ⟨x,i,rfl⟩ := mem_family.mp j
    have e : s ∈ family (faces x) := by
      rw [deletions (certified_induced.size _ i)]
      exact mem_powersetCard.mpr ⟨k,d⟩
    obtain ⟨y,l,f⟩ := mem_family.mp e
    exact ⟨y,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨x,i,l⟩),f⟩
  rintro ⟨y,l,rfl⟩
  obtain ⟨x,i,j⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp l)
  have e := unpack_family.mpr j
  rw [deletions (certified_induced.size _ i),mem_powersetCard] at e
  exact ⟨e.2,_,unpack_family.mpr i,e.1⟩

theorem size_shadow : #(shadow twelve) = 26 := by
  rw [rows_shadow,family_size Induced.shadow.1,Induced.shadow.2.1]

theorem rows_induced : tetrahedra univ (shadow twelve) = twelve := by
  ext s
  rw [mem_tetrahedra]
  constructor
  · rintro ⟨_,d,h⟩
    obtain ⟨x,rfl⟩ := unpack_surj s
    have k : x.cpop = 4#7 := BitVec.toNat_inj.mp ((unpack_size x).symm.trans d)
    apply unpack_family.mpr
    apply (Induced.clique_family x k).mp
    intro y i
    have e := unpack_family.mpr i
    rw [deletions k,mem_powersetCard] at e
    have m := h _ e.1 e.2
    rw [rows_shadow] at m
    exact unpack_family.mp m
  intro i
  exact ⟨subset_univ _,certified_induced.four i,fun a p f => mem_shadow.mpr ⟨f,s,i,p⟩⟩

theorem sharp_twelve :
    #twelve = 12 ∧ #(shadow twelve) = 26 ∧ tetrahedra univ (shadow twelve) = twelve ∧
    exactFamily twelve ∧
    (∃ M ⊆ twelve, packing 4 M ∧ #M = 3) ∧
    (∀ N ⊆ twelve, packing 4 N → #N ≤ 3) ∧
    (∃ A, coversByTriples twelve A ∧ #A = 5) ∧
    (∀ B, coversByTriples twelve B → 5 ≤ #B) :=
  ⟨size_twelve,size_shadow,rows_induced,certified_induced.extrema⟩

theorem sharp_fourteen :
    #fourteen = 14 ∧ exactFamily fourteen ∧
    (∃ M ⊆ fourteen, packing 4 M ∧ #M = 3) ∧
    (∀ N ⊆ fourteen, packing 4 N → #N ≤ 3) ∧
    (∃ A, coversByTriples fourteen A ∧ #A = 5) ∧
    (∀ B, coversByTriples fourteen B → 5 ≤ #B) :=
  ⟨size_fourteen,certified_mixed.extrema⟩

end PrivateCover.Equality
