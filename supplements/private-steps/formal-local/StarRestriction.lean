module

public import StarSwaps
import all PrivateDirections

@[expose] public section

/-!
# Freezing the other representatives

Local tests are taken in the family of rows avoiding every frozen
representative. Restoring those representatives preserves the private
lists, including after a change of the active packing.
-/

namespace PrivateCover
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
variable {F M I R : Finset (Row α)} {u v w p q r : Row α}

noncomputable def remaining (k : ℕ) (F R : Finset (Row α)) : Finset (Row α) := by
  classical
  exact F.filter fun t => ∀ z ∈ R, Avoid k t z

theorem mem_remaining : u ∈ remaining k F R ↔ u ∈ F ∧ ∀ z ∈ R, Avoid k u z := by
  classical
  exact mem_filter

private theorem outside (size : ∀ a ∈ F, #a = k)
    (hu : u ∈ remaining k F R) : u ∉ R := by
  obtain ⟨h,all⟩ := mem_remaining.mp hu
  exact fun hin => avoids_ne (size u h) (all u hin) rfl

theorem private_remaining (size : ∀ a ∈ F, #a = k) (hu : u ∉ R) :
    Private k (remaining k F R) I u p ↔ Private k F (I ∪ R) u p := by
  constructor
  · intro h
    obtain ⟨hf,all⟩ := mem_remaining.mp h.1
    refine ⟨hf,?_,h.2.2.1,?_⟩
    · exact fun hp => (mem_union.mp hp).elim h.2.1 (outside size h.1)
    intro z hz ne
    exact (mem_union.mp hz).elim (fun hI => h.2.2.2 z hI ne) (all z)
  intro h
  refine ⟨mem_remaining.mpr ⟨h.1,?_⟩,fun hp => h.2.1 (mem_union_left _ hp),h.2.2.1,?_⟩
  · intro z hz
    exact h.2.2.2 z (mem_union_right _ hz) (fun he => hu (he ▸ hz))
  exact fun z hz => h.2.2.2 z (mem_union_left _ hz)

private theorem active (sub : M ⊆ F) (pk : Packing k M) (hi : I ⊆ M) :
    I ⊆ remaining k F (M \ I) := by
  intro u hu
  refine mem_remaining.mpr ⟨sub (hi hu),?_⟩
  intro z hz
  obtain ⟨zm,zi⟩ := mem_sdiff.mp hz
  exact pk _ (hi hu) _ zm (fun h => zi (h ▸ hu))

private theorem packing_subset (pk : Packing k M) (hi : I ⊆ M) : Packing k I :=
  fun _ hu _ hv => pk _ (hi hu) _ (hi hv)

private theorem restore (ps : Packing k I) (pr : Packing k R)
    (sub : I ⊆ remaining k F R) : Packing k (I ∪ R) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with xi | xr <;> rcases mem_union.mp hy with yi | yr
  · exact ps _ xi _ yi ne
  · exact (mem_remaining.mp (sub xi)).2 y yr
  · exact flip ((mem_remaining.mp (sub yi)).2 x xr)
  exact pr _ xr _ yr ne

theorem maximum_remaining (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (hi : I ⊆ M) :
    Maximum k (remaining k F (M \ I)) I := by
  intro S hs ps
  have pk' := restore ps (packing_subset pk (sdiff_subset (s := M) (t := I))) hs
  have sub' : S ∪ (M \ I) ⊆ F :=
    union_subset (fun _ hz => (mem_remaining.mp (hs hz)).1) (Subset.trans sdiff_subset sub)
  have bd := mx _ sub' pk'
  have dis : Disjoint S (M \ I) := disjoint_left.mpr fun _ hz => outside size (hs hz)
  rw [card_union_of_disjoint dis] at bd
  have hh := card_sdiff_add_card_eq_card hi
  omega

private theorem return_active (hi : I ⊆ M) : I ∪ (M \ I) = M := by
  ext x
  simp only [mem_union,mem_sdiff]
  exact ⟨fun h => h.elim (fun h' => hi h') And.left,
    fun h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩⟩

private theorem restore_change (hu : u ∉ R) (I : Finset (Row α)) (p : Row α) :
    changeRow (I ∪ R) u p = changeRow I u p ∪ R := by
  ext z
  simp only [changeRow,mem_insert,mem_erase,mem_union]
  grind

private theorem step_inside (sub : I ⊆ remaining k F R)
    (h : Private k (remaining k F R) I u p) :
    changeRow I u p ⊆ remaining k F R := by
  intro z hz
  rcases mem_insert.mp hz with he|her
  · exact he.symm ▸ h.1
  exact sub (mem_erase.mp her).2

private theorem keep_positive (size : ∀ a ∈ F, #a = k) (sub : I ⊆ remaining k F R)
    (pos : Positive k F (I ∪ R)) : Positive k (remaining k F R) I := by
  intro u hu
  obtain ⟨p,hp⟩ := pos _ (mem_union_left _ hu)
  exact ⟨p,(private_remaining size (outside size (sub hu))).mpr hp⟩

private theorem keep_one (size : ∀ a ∈ F, #a = k) (sub : I ⊆ remaining k F R)
    (pos : OneMore k F (I ∪ R)) : OneMore k (remaining k F R) I := by
  refine ⟨keep_positive size sub pos.1,?_⟩
  intro u hu p hp
  have ne := outside size (sub hu)
  have h := pos.2 _ (mem_union_left _ hu) p ((private_remaining size ne).mp hp)
  rw [restore_change ne] at h
  exact keep_positive size (step_inside sub hp) h

/-- All two-step tests in the original family imply the corresponding
tests in every restriction to active positions. -/
theorem tested_remaining (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (test : Tested k F M) (hi : I ⊆ M) :
    Tested k (remaining k F (M \ I)) I := by
  have act := active sub pk hi
  have pos : Tested k F (I ∪ (M \ I)) := by rw [return_active hi];exact test
  refine ⟨keep_positive size act pos.1,?_⟩
  intro u hu p hp
  have ne := outside size (act hu)
  have h := pos.2 _ (mem_union_left _ hu) p ((private_remaining size ne).mp hp)
  rw [restore_change ne] at h
  exact keep_one size (step_inside act hp) h

private theorem single_remaining (size : ∀ a ∈ F, #a = k) (hi : I ⊆ M)
    (hu : u ∈ I) (s : Single k F M u p) : Single k (remaining k F (M \ I)) I u p := by
  have ne : u ∉ M \ I := fun h => (mem_sdiff.mp h).2 hu
  have eq (z : Row α) : Private k (remaining k F (M \ I)) I u z ↔ Private k F M u z := by
    rw [private_remaining size ne,return_active hi]
  exact ⟨(eq _).mpr s.1,fun t ht => s.2 t ((eq t).mp ht)⟩

theorem restrictedStar (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M)
    (hu : u ∈ M) (hv : v ∈ M) (hw : w ∈ M)
    (uv : u ≠ v) (uw : u ≠ w)
    (hp : Single k F M u p) (hq : Private k F M v q) (hr : Single k F M w r)
    (pq : Touch k p q) (pr : Touch k p r)
    (test : Tested k (remaining k F (M \ {u,v,w})) {u,v,w})
    {e f : α} (ep : e ∈ p \ u) (fq : f ∈ q \ v) (fr : f ∈ r \ w) (ef : e ≠ f) : v = w := by
  by_contra vw
  have hi : ({u,v,w} : Finset (Row α)) ⊆ M := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have act := active sub pk hi
  have P := single_remaining size hi (by simp : u ∈ ({u,v,w} : Finset (Row α))) hp
  have R := single_remaining size hi (by simp : w ∈ ({u,v,w} : Finset (Row α))) hr
  have Q : Private k (remaining k F (M \ {u,v,w})) {u,v,w} v q := by
    rw [private_remaining size (by simp),return_active hi]
    exact hq
  exact equalTipForbidden (fun _ ha => size _ (mem_remaining.mp ha).1)
    (act (by simp)) (act (by simp)) (act (by simp)) (maximum_remaining size sub pk mx hi)
    uv uw vw (packing_subset pk hi) test P Q R pq pr ep fq fr ef

end PrivateCover
