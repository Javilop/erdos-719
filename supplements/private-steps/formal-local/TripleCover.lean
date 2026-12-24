module

public import TriplePayments
import all PrivateDirections

@[expose] public section

/-!
# A rank-three covering theorem with exceptions

For the unexceptional positions one selected private row suffices.
Only relevant contacts must have unequal tips. There is no assumption
of uniqueness or of positivity after any changes.
-/

namespace PrivateCover
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {F M D : Finset (Row α)} {P : Row α → Row α}

/-- Pairs covering triples with an exceptional set D. -/
theorem tripleCover (size : ∀ a ∈ F, #a = 3) (sub : M ⊆ F)
    (pk : Packing 3 M) (mx : Maximum 3 F M) (ds : D ⊆ M)
    (priv : ∀ u ∈ M \ D, Private 3 F M u (P u))
    (unequal : UnequalContacts 3 (M \ D) P) :
    ∃ A : Finset (Row α), Faces 3 A ∧ A.card ≤ 2*M.card + D.card ∧
      ∀ t ∈ F, Hits A t := by
  let I := M \ D
  have inc : I ⊆ M := sdiff_subset
  obtain ⟨T,plan⟩ := triplePlan size sub pk inc priv unequal
  let buy := fun u => ({u ∩ P u,T u} : Finset (Row α))
  let A := D.biUnion allFaces ∪ I.biUnion buy
  have base (u) (hu : u ∈ I) : u ∩ P u ∈ A :=
    mem_union_right _ (mem_biUnion.mpr ⟨u,hu,by simp [buy]⟩)
  have pay (u) (hu : u ∈ I) : T u ∈ A :=
    mem_union_right _ (mem_biUnion.mpr ⟨u,hu,by simp [buy]⟩)
  refine ⟨A,?_,?_,?_⟩
  · intro g hg
    rcases mem_union.mp hg with hd | hi
    · obtain ⟨u,hu,hh⟩ := mem_biUnion.mp hd
      obtain ⟨d,hdu,rfl⟩ := mem_image.mp hh
      rw [card_erase_add_one hdu,size u (sub (ds hu))]
    obtain ⟨u,hu,hh⟩ := mem_biUnion.mp hi
    simp only [buy,mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact (privateShape size sub (inc hu) (priv _ hu)).1
    rw [plan.size _ hu]
  · have c1 := unionBound D allFaces 3 (fun u hu => card_image_le.trans (size u (sub (ds hu))).le)
    have c2 := unionBound I buy 2 (fun u _ => by
      have hh := card_insert_le (u ∩ P u) ({T u} : Finset (Row α))
      rw [card_singleton] at hh
      exact hh)
    have hc : #I + #D = #M := card_sdiff_add_card_eq_card ds
    apply (card_union_le _ _).trans
    omega
  apply pooledCover size sub pk mx A A (Subset.refl _)
  intro t ht miss
  have own (u) (hu : u ∈ M) (ut : Touch 3 u t) : u ∈ I := by
    refine mem_sdiff.mpr ⟨hu,?_⟩
    intro hd
    obtain ⟨g,hg,gs⟩ := allHit (by decide : 3 ≤ 3) (size _ (sub hu)) ut
    exact miss ⟨g,mem_union_left _ (mem_biUnion.mpr ⟨u,hd,hg⟩),gs⟩
  refine ⟨P,?_,?_⟩
  · intro u hu ut
    have ui := own u hu ut
    exact ⟨priv u ui,tripleMiss size sub inc priv plan base pay miss ui ut⟩
  rintro ⟨u,v,hu,hv,uv,ut,vt,both⟩
  have ui := own u hu ut
  have vi := own v hv vt
  have edge : Relevant 3 I P u v :=
    ⟨ui,vi,uv,(common (size _ ht) ut vt (pk _ hu _ hv uv)).1,both⟩
  rcases plan.direction u v edge with l|r
  · exact ⟨u,v,⟨hu,hv,uv,ut,vt,both⟩,fun d hd => (l d hd) ▸ pay u ui⟩
  exact ⟨v,u,⟨hv,hu,uv.symm,vt,ut,rev both⟩,fun d hd => (r d hd) ▸ pay v vi⟩

/-- In particular, two faces per packed triple suffice with no
exceptional positions. The chosen private rows may be nonunique. -/
theorem tripleGlobal (size : ∀ a ∈ F, #a = 3) (sub : M ⊆ F)
    (pk : Packing 3 M) (mx : Maximum 3 F M)
    (priv : ∀ u ∈ M, Private 3 F M u (P u)) (unequal : UnequalContacts 3 M P) :
    ∃ A : Finset (Row α), Faces 3 A ∧ A.card ≤ 2*M.card ∧
      ∀ t ∈ F, Hits A t := by
  have h := tripleCover size sub pk mx (empty_subset _) (P := P) (by simpa) (by simpa)
  simpa using h

end PrivateCover
