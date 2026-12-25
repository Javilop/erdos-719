module

public import UniqueTriples
import all PrivateDirections

/-! One alternative after deleting a specified row is equivalent to exactly one private replacement in the finite family. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Equality
open Finset Submission PrivateReplacements.Sharp
open scoped Classical
set_option autoImplicit false

variable {F A B M N H : Finset (Finset (Fin 7))} {s t u v w p q : Finset (Fin 7)}
  {L : List (BitVec 7)} {x y z a b c d : BitVec 7}


theorem Certified.alternatives {w : BitVec 7} (g : Certified L) (p : pack₃ L x y z) :
    replacement 4 (family L) (trio x y z) (unpack z) (unpack w) ↔
      w ∈ (extensions L x y).erase z := by
  have n : (extensions L x y).Nodup := g.nodup.filter _
  rw [n.mem_erase_iff]
  obtain ⟨i,j,k,a,b,c⟩ := p
  have h : pack₃ L x y z := ⟨i,j,k,a,b,c⟩
  have f : unpack x ≠ unpack z :=
    avoids_ne (g.four (unpack_family.mpr i)) (pack_avoid.mp b)
  have l : unpack y ≠ unpack z :=
    avoids_ne (g.four (unpack_family.mpr j)) (pack_avoid.mp c)
  constructor
  · rintro ⟨m,e,_,r⟩
    refine ⟨fun q => e (by rw [q];simp [trio]),List.mem_filter.mpr ⟨unpack_family.mp m,?_⟩⟩
    have u := pack_avoid.mpr (flip (show Avoid 4 (unpack w) (unpack x) from
      r _ (by simp [trio]) f))
    have v := pack_avoid.mpr (flip (show Avoid 4 (unpack w) (unpack y) from
      r _ (by simp [trio]) l))
    simp [u,v]
  rintro ⟨m,e⟩
  obtain ⟨a',b'⟩ := List.mem_filter.mp e
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at b'
  have u : Avoid 4 (unpack w) (unpack x) := flip (show Avoid 4 _ _ from pack_avoid.mp b'.1)
  have v : Avoid 4 (unpack w) (unpack y) := flip (show Avoid 4 _ _ from pack_avoid.mp b'.2)
  have w' := unpack_family.mpr a'
  refine ⟨w',?_,pack_touch.mp (no_fourth g.good h a' b'.1 b'.2),?_⟩
  · simp only [trio,mem_insert,mem_singleton,not_or]
    exact ⟨avoids_ne (g.four w') u,avoids_ne (g.four w') v,fun t => m (unpack_inj t)⟩
  intro t r s
  simp only [trio,mem_insert,mem_singleton] at r
  rcases r with rfl | rfl | rfl
  · exact u
  · exact v
  exact False.elim (s rfl)

theorem Certified.exactness (g : Certified L) : exactFamily (family L) := by
  refine ⟨fun _ i => g.four i,?_⟩
  intro N s k m u i
  obtain ⟨a,b,c,h⟩ := g.witness
  obtain ⟨d,f,l⟩ := g.packed h
  obtain ⟨x,y,z,p,rfl,rfl⟩ := g.locate s k (l ▸ m _ d f) i
  obtain ⟨w,e⟩ := List.length_eq_one_iff.mp (unique_replacement g.good p)
  refine ⟨unpack w,(g.alternatives p).mpr (by rw [e];simp),?_⟩
  intro q v
  obtain ⟨w',rfl⟩ := unpack_surj q
  exact congrArg unpack (List.mem_singleton.mp (e ▸ (g.alternatives p).mp v))

theorem Certified.extrema (g : Certified L) :
    exactFamily (family L) ∧
    (∃ M ⊆ family L, packing 4 M ∧ #M = 3) ∧
    (∀ N ⊆ family L, packing 4 N → #N ≤ 3) ∧
    (∃ A, coversByTriples (family L) A ∧ #A = 5) ∧
    (∀ B, coversByTriples (family L) B → 5 ≤ #B) := by
  obtain ⟨x,y,z,h⟩ := g.witness
  have p := g.packed h
  refine ⟨g.exactness,⟨_,p⟩,fun _ i j => g.maximum i j,?_,fun _ l => cover_lower g.size g.lower l⟩
  obtain ⟨N,s,k,_,C,_,a,_,b⟩ := four_extrema g.exactness
  have u := g.maximum s k
  have v := cover_lower g.size g.lower a
  exact ⟨C,a,by omega⟩

end PrivateCover.Equality
