module

public import UniqueSeven
import all PrivateDirections

/-! Under the bijection every list of deletions is exactly the entire family of triples of the row. This also transfers arbitrary, noncanonical cover candidates. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Equality
open Finset Submission PrivateReplacements.Sharp
open scoped Classical
set_option autoImplicit false

variable {F A B M N H : Finset (Finset (Fin 7))} {s t u v w p q : Finset (Fin 7)}
  {L : List (BitVec 7)} {x y z a b c d : BitVec 7}


def family (L : List (BitVec 7)) := L.toFinset.image unpack

theorem mem_family : s ∈ family L ↔ ∃ x ∈ L, unpack x = s := by
  simp only [family,mem_image,List.mem_toFinset]

theorem unpack_family : unpack x ∈ family L ↔ x ∈ L := by
  rw [mem_family]
  exact ⟨fun ⟨y,i,e⟩ => unpack_inj e ▸ i,fun i => ⟨x,i,rfl⟩⟩

theorem family_size (n : L.Nodup) : #(family L) = L.length := by
  rw [family,card_image_of_injective _ unpack_inj,List.toFinset_card_of_nodup n]

set_option maxHeartbeats 2500000 in
theorem deletion_data (h : x.cpop = 4#7) :
    (faces x).Nodup ∧ (faces x).length = 4 ∧
      ∀ y ∈ faces x, y.cpop = 3#7 ∧ x &&& y = y := by
  have t : Induced.masks.all (fun r => r.cpop != 4#7 ||
      (decide (faces r).Nodup && (faces r).length == 4 &&
       (faces r).all fun y => y.cpop == 3#7 && (r &&& y) == y)) = true := by
    decide +kernel
  have p := List.all_eq_true.mp t x (List.mem_ofFn.mpr ⟨x.toFin,rfl⟩)
  simpa [h,and_assoc] using p

theorem deletions (h : x.cpop = 4#7) : family (faces x) = (unpack x).powersetCard 3 := by
  obtain ⟨n,l,g⟩ := deletion_data h
  apply eq_of_subset_of_card_le
  · intro s i
    obtain ⟨y,j,rfl⟩ := mem_family.mp i
    obtain ⟨a,b⟩ := g _ j
    apply mem_powersetCard.mpr
    refine ⟨?_,by rw [unpack_size,a];decide⟩
    have e := unpack_and x y
    rw [b] at e
    exact fun _ m => (mem_inter.mp (e ▸ m)).1
  rw [family_size n,l,card_powersetCard,unpack_size,h]
  decide

def encode (s : Finset (Fin 7)) := (unpack_surj s).choose

theorem unpack_encode (s : Finset (Fin 7)) : unpack (encode s) = s :=
  (unpack_surj s).choose_spec

theorem cover_list (h : ∀ x ∈ L, x.cpop = 4#7) (q : coversByTriples (family L) A) :
    Covers (A.toList.map encode) L := by
  intro x i
  obtain ⟨s,j,k⟩ := q.2 _ (unpack_family.mpr i)
  refine ⟨encode s,List.mem_map.mpr ⟨s,mem_toList.mpr j,rfl⟩,?_⟩
  rw [←unpack_family,deletions (h x i),unpack_encode]
  exact mem_powersetCard.mpr ⟨k,q.1 _ j⟩

theorem cover_lower (h : ∀ x ∈ L, x.cpop = 4#7)
    (b : ∀ T, Covers T L → 5 ≤ T.length) (q : coversByTriples (family L) A) :
    5 ≤ #A := by simpa using b _ (cover_list h q)

end PrivateCover.Equality
