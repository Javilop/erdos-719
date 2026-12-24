module

public import TripleCover
import all PrivateDirections

@[expose] public section

/-!
# Removing positions whose directions fit their budget

A removed position pays all its remaining incident directions.
Equal-tip contacts are allowed up to this point. Only the final
set of positions uses the unequal-tip assignment.
-/

namespace PrivateCover
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {F M D I J : Finset (Row α)} {P C : Row α → Row α}
variable {u v : Row α} {k : ℕ}

/-- Distinct labels at u on all relevant contacts with the current set I. -/
noncomputable def labelsAt (k : ℕ) (I : Finset (Row α)) (P : Row α → Row α) (u : Row α) : Row α := by
  classical
  exact (I.filter fun v => Relevant k I P u v).biUnion fun v => dir u v (P u) (P v)

/-- A finite deletion sequence. At each deletion use the directions in
the current set. The sequence may stop at any point. -/
inductive Peel (k : ℕ) (P : Row α → Row α) :
    Finset (Row α) → Finset (Row α) → Prop where
  | stop (I : Finset (Row α)) : Peel k P I I
  | drop {I J : Finset (Row α)} {u : Row α} (hu : u ∈ I)
      (cheap : #(labelsAt k I P u) ≤ k-3) (rest : Peel k P (I.erase u) J) : Peel k P I J

theorem Peel.subset (seq : Peel k P I J) : J ⊆ I := by
  induction seq with
  | stop => exact Subset.refl _
  | drop _ _ _ ih => exact Subset.trans ih (erase_subset _ _)

private theorem paid_by_labels (edge : Relevant k I P u v) :
    dir u v (P u) (P v) ⊆ labelsAt k I P u := by
  classical
  intro d hd
  exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨edge.2.1,edge⟩,hd⟩

/-- An assignment on the final set extends to the original set. -/
theorem Peel.extend (seq : Peel k P I J) (plan : Assign k J P C) :
    ∃ B, Assign k I P B := by
  induction seq with
  | stop => exact ⟨C,plan⟩
  | @drop S T a _ cheap _ ih =>
    obtain ⟨B,hb,covers⟩ := ih plan
    let pay := fun u => if u = a then labelsAt k S P a else B u
    refine ⟨pay,?_,?_⟩
    · intro u hu
      by_cases h : u = a
      · subst u
        simpa [pay] using cheap
      simpa [pay,h] using hb u (mem_erase.mpr ⟨h,hu⟩)
    intro u hu v hv ne inter touch
    have edge : Relevant k S P u v := ⟨hu,hv,ne,inter,touch⟩
    by_cases ua : u = a
    · subst u
      exact Or.inl (by simpa [pay] using paid_by_labels edge)
    by_cases va : v = a
    · subst v
      exact Or.inr (by simpa [pay] using paid_by_labels edge.swap)
    simpa [pay,ua,va] using
      covers u (mem_erase.mpr ⟨ua,hu⟩) v (mem_erase.mpr ⟨va,hv⟩) ne inter touch

/-- Only repeated neighbour tips on a star of unequal-tip contacts
require a local test. The centre and one neighbour must be single. -/
def RepeatedTests (k : ℕ) (F M J : Finset (Row α)) (P : Row α → Row α) : Prop :=
  ∀ u ∈ J, ∀ v ∈ J, ∀ w ∈ J, u ≠ v → u ≠ w → v ≠ w →
    Touch k (P u) (P v) → Touch k (P u) (P w) →
    P u \ u ≠ P v \ v → P v \ v = P w \ w →
    Single k F M u (P u) ∧ (Single k F M v (P v) ∨ Single k F M w (P w)) ∧
      Tested k (remaining k F (M \ {u,v,w})) {u,v,w}

private theorem repeated_impossible (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (inc : J ⊆ M)
    (priv : ∀ a ∈ J, Private k F M a (P a))
    (checks : RepeatedTests k F M J P)
    (tip : Row α → α) (eq : ∀ a ∈ J, P a \ a = {tip a})
    (u : Row α) (hu : u ∈ J) (v : Row α) (hv : v ∈ J) (w : Row α) (hw : w ∈ J)
    (uv : u ≠ v) (uw : u ≠ w) (pq : Touch k (P u) (P v)) (pr : Touch k (P u) (P w))
    (diff : tip u ≠ tip v) (same : tip v = tip w) : v = w := by
  by_contra vw
  have neq : P u \ u ≠ P v \ v := by rw [eq u hu,eq v hv]; simp [diff]
  have equal : P v \ v = P w \ w := by rw [eq v hv,eq w hw,same]
  obtain ⟨cent,leaf,test⟩ := checks u hu v hv w hw uv uw vw pq pr neq equal
  have ep : tip u ∈ P u \ u := by rw [eq u hu]; simp
  have fq : tip v ∈ P v \ v := by rw [eq v hv]; simp
  have fr : tip v ∈ P w \ w := by rw [← equal]; exact fq
  rcases leaf with sv|sw
  · have perm : ({u,w,v} : Finset (Row α)) = {u,v,w} := by rw [pair_comm w v]
    have h := restrictedStar size sub pk mx (inc hu) (inc hw) (inc hv) uw uv cent (priv w hw)
      sv pr pq (by rw [perm]; exact test) ep fr fq diff
    exact vw h.symm
  exact vw (restrictedStar size sub pk mx (inc hu) (inc hv) (inc hw) uv uw cent
    (priv v hv) sw pq pr test ep fq fr diff)

theorem assignmentAfterTests (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (inc : J ⊆ M)
    (priv : ∀ a ∈ J, Private k F M a (P a))
    (unequal : UnequalContacts k J P) (checks : RepeatedTests k F M J P) :
    ∃ C, Assign k J P C := by
  classical
  by_cases h : J.Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨_,_,b,_⟩ := privateShape size sub (inc ha) (priv _ ha)
    have tips (u : Row α) : ∃ t : α, u ∈ J → P u \ u = {t} := by
      by_cases hu : u ∈ J
      · obtain ⟨_,_,_,t,_,add,_⟩ := privateShape size sub (inc hu) (priv _ hu)
        exact ⟨t,fun _ => add⟩
      exact ⟨b,fun h' => (hu h').elim⟩
    choose tip eq using tips
    have add (u) (hu : u ∈ J) : tip u ∈ P u \ u := by rw [eq u hu];simp
    have localPriv (u) (hu : u ∈ J) : Private k F J u (P u) := by
      obtain ⟨hf,hn,ct,all⟩ := priv _ hu
      exact ⟨hf,fun h => hn (inc h),ct,fun v hv => all v (inc hv)⟩
    obtain ⟨out,hb,dest,ar⟩ := typeA hk size P localPriv tip add
      (repeated_impossible size sub pk mx inc priv checks tip eq)
    let pay := fun u => (out u).biUnion fun v => dir u v (P u) (P v)
    refine ⟨pay,?_,?_⟩
    · intro u hu
      have h := unionBound (out u) (fun v => dir u v (P u) (P v)) 1 (by
        intro v hv
        obtain ⟨vj,touch⟩ := dest u v hv
        exact dirCard (size _ (priv _ hu).1) (size _ (priv _ vj).1) touch (priv _ vj).2.2.1)
      rw [Nat.mul_one] at h
      exact h.trans (hb u)
    intro u hu v hv ne inter touch
    have diff : tip u ≠ tip v := by
      intro he
      apply unequal u hu v hv ne inter touch
      rw [eq u hu,eq v hv,he]
    rcases ar u hu v hv ne touch diff with left|right
    · exact Or.inl (fun _ hz => mem_biUnion.mpr ⟨v,left,hz⟩)
    exact Or.inr (fun _ hz => mem_biUnion.mpr ⟨u,right,hz⟩)
  exact ⟨fun _ => ∅,fun _ hu => (h ⟨_,hu⟩).elim,fun _ hu => (h ⟨_,hu⟩).elim⟩

/-- Equal-tip contacts and rich positions are allowed in the deleted
part. Only the final set J needs the displayed tests. -/
theorem peeledCover (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (ds : D ⊆ M)
    (priv : ∀ a ∈ M \ D, Private k F M a (P a))
    (seq : Peel k P (M \ D) J)
    (unequal : UnequalContacts k J P) (checks : RepeatedTests k F M J P) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) + D.card ∧
      ∀ t ∈ F, Hits A t := by
  have inc : J ⊆ M := Subset.trans seq.subset sdiff_subset
  obtain ⟨C,plan⟩ := assignmentAfterTests hk size sub pk mx inc
    (fun u hu => priv u (seq.subset hu)) unequal checks
  obtain ⟨B,full⟩ := seq.extend plan
  exact cover (by omega : 3 ≤ k) size sub pk mx ds priv full

/-- A direct form of the local test. Only positions in the final
set J have to be single. The test freezes every position outside
the three positions under consideration, including the deleted ones. -/
theorem peeledLocal (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (ds : D ⊆ M)
    (priv : ∀ a ∈ M \ D, Private k F M a (P a))
    (seq : Peel k P (M \ D) J)
    (single : ∀ a ∈ J, Single k F M a (P a))
    (unequal : UnequalContacts k J P) (tests : StarTests k F M (M \ J) P) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) + D.card ∧
      ∀ t ∈ F, Hits A t := by
  apply peeledCover hk size sub pk mx ds priv seq unequal
  have act (u) (hu : u ∈ J) : u ∈ M \ (M \ J) := mem_sdiff.mpr
    ⟨(mem_sdiff.mp (seq.subset hu)).1,fun h => (mem_sdiff.mp h).2 hu⟩
  intro u hu v hv w hw uv uw vw pq pr _ _
  exact ⟨single _ hu,Or.inl (single _ hv),tests _ (act u hu) _ (act v hv) _ (act w hw)
    uv uw vw pq pr⟩

/-- Global two-step positivity implies all the required local tests. -/
theorem peeledGlobal (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M)
    (priv : ∀ a ∈ M, Private k F M a (P a)) (seq : Peel k P M J)
    (single : ∀ a ∈ J, Single k F M a (P a)) (unequal : UnequalContacts k J P)
    (test : Tested k F M) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) ∧
      ∀ t ∈ F, Hits A t := by
  have h := peeledLocal hk size sub pk mx (empty_subset _) (P := P)
    (by simpa) (by simpa using seq) single unequal (globalStarTests size sub pk test _ P)
  simpa using h

/-- If all positions can be deleted this way, the bound already
follows from the selected private rows for every rank at least three. -/
theorem fullyPeeled (hk : 3 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (ds : D ⊆ M)
    (priv : ∀ a ∈ M \ D, Private k F M a (P a))
    (seq : Peel k P (M \ D) ∅) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) + D.card ∧
      ∀ t ∈ F, Hits A t := by
  have nil : Assign k ∅ P (fun _ => ∅) :=
    ⟨fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨B,full⟩ := seq.extend nil
  exact cover hk size sub pk mx ds priv full

end PrivateCover
