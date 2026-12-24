module

public import StarRestriction
import all PrivateDirections

@[expose] public section

/-!
# Covering after local tests on private contacts

The exchange and the Hall assignment are the published proofs in
PrivateDirections. The two-step tests now supply the local label
condition used by that assignment.
-/

namespace PrivateCover
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
variable {F M D : Finset (Row α)} {P : Row α → Row α} {u p : Row α}

/-- Only triples whose selected private rows make a two-edge star
are tested. All other representatives stay fixed. -/
def StarTests (k : ℕ) (F M D : Finset (Row α)) (P : Row α → Row α) : Prop :=
  ∀ u ∈ M \ D, ∀ v ∈ M \ D, ∀ w ∈ M \ D, u ≠ v → u ≠ w → v ≠ w →
    Touch k (P u) (P v) → Touch k (P u) (P w) →
    Tested k (remaining k F (M \ {u,v,w})) {u,v,w}

/-- For unequal-tip contacts, two neighbours cannot use the same
tip at a single centre if at least one of them is single. -/
theorem localTipsFromTests (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M)
    (priv : ∀ u ∈ M \ D, Private k F M u (P u))
    (test : StarTests k F M D P)
    (tip : Row α → α) (added : ∀ u ∈ M \ D, tip u ∈ P u \ u)
    (u : Row α) (hu : u ∈ M \ D) (v : Row α) (hv : v ∈ M \ D) (w : Row α) (hw : w ∈ M \ D)
    (uv : u ≠ v) (uw : u ≠ w)
    (pq : Touch k (P u) (P v)) (pr : Touch k (P u) (P w))
    (ef : tip u ≠ tip v) (same : tip v = tip w)
    (central : Single k F M u (P u))
    (other : Single k F M v (P v) ∨ Single k F M w (P w)) : v = w := by
  by_contra vw
  have um := (mem_sdiff.mp hu).1
  have vm := (mem_sdiff.mp hv).1
  have wm := (mem_sdiff.mp hw).1
  have ep := added _ hu
  have fq := added _ hv
  have fr : tip v ∈ P w \ w := by rw [same]; exact added _ hw
  rcases other with sv|sw
  · have eq := restrictedStar size sub pk mx um wm vm uw uv central (priv _ hw) sv pr pq
      (test u hu w hw v hv uw uv (Ne.symm vw) pr pq) ep fr fq ef
    exact vw eq.symm
  exact vw (restrictedStar size sub pk mx um vm wm uv uw central (priv _ hv) sw pq pr
    (test u hu v hv w hw uv uw vw pq pr) ep fq fr ef)

/-- A packing may contain exceptional and rich positions. Where two
unequal-tip contacts use a repeated neighbour label, require a single
centre and at least one single neighbour. The resulting assignments
handle every contact of unequal tips. -/
theorem assignUnequal (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M)
    (priv : ∀ u ∈ M \ D, Private k F M u (P u))
    (test : StarTests k F M D P)
    (tip : Row α → α) (added : ∀ u ∈ M \ D, tip u ∈ P u \ u)
    (simple : ∀ u ∈ M \ D, ∀ v ∈ M \ D, ∀ w ∈ M \ D, u ≠ v → u ≠ w → v ≠ w →
      Touch k (P u) (P v) → Touch k (P u) (P w) → tip u ≠ tip v → tip v = tip w →
      Single k F M u (P u) ∧ (Single k F M v (P v) ∨ Single k F M w (P w))) :
    ∃ out : Row α → Finset (Row α), (∀ u, (out u).card ≤ k-3) ∧
      (∀ u, ∀ v ∈ out u, v ∈ M \ D ∧ Touch k (P u) (P v)) ∧
      (∀ u ∈ M \ D, ∀ v ∈ M \ D, u ≠ v → Touch k (P u) (P v) → tip u ≠ tip v →
        v ∈ out u ∨ u ∈ out v) := by
  have active : ∀ u ∈ M \ D, Private k F (M \ D) u (P u) := by
    intro u hu
    obtain ⟨hit,hn,ct,all⟩ := priv _ hu
    exact ⟨hit,fun h => hn (mem_sdiff.mp h).1,ct,fun v hv => all v (mem_sdiff.mp hv).1⟩
  apply typeA hk size P active tip added
  intro u hu v hv w hw uv uw pq pr ef same
  by_cases vw : v = w
  · exact vw
  obtain ⟨cent,leaf⟩ := simple u hu v hv w hw uv uw vw pq pr ef same
  exact localTipsFromTests size sub pk mx priv test tip added u hu v hv w hw uv uw pq pr ef same cent leaf

private theorem tipSet (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (hu : u ∈ M) (hp : Private k F M u p) : ∃ a : α, p \ u = {a} := by
  have su := size _ (sub hu)
  have sp := size _ hp.1
  have hn : ¬ p ⊆ u := fun h =>
    hp.2.1 ((eq_of_subset_of_card_le h (su.trans sp.symm).le).symm ▸ hu)
  obtain ⟨a,ha,an⟩ := not_subset.mp hn
  refine ⟨a,?_⟩
  ext z
  exact ⟨fun hz => mem_singleton.mpr (card_le_one.mp (diffSmall sp (rev hp.2.2.1))
    z hz a (mem_sdiff.mpr ⟨ha,an⟩)),fun hz => (mem_singleton.mp hz).symm ▸ mem_sdiff.mpr ⟨ha,an⟩⟩

/-- Only selected contacts of owners of a possible common target
need unequal tips. No global injectivity assumption is imposed. -/
def UnequalContacts (k : ℕ) (I : Finset (Row α)) (P : Row α → Row α) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → #(u ∩ v) + 2 = k → Touch k (P u) (P v) →
    P u \ u ≠ P v \ v

/-- The local two-step criterion with exceptional set D in the
single-position case with unequal tips on relevant contacts. -/
theorem singleLocalCover (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (ds : D ⊆ M)
    (single : ∀ u ∈ M \ D, Single k F M u (P u))
    (test : StarTests k F M D P)
    (unequal : UnequalContacts k (M \ D) P) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) + D.card ∧
      ∀ t ∈ F, Hits A t := by
  classical
  have priv := fun u hu => (single u hu).1
  by_cases h : (M \ D).Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,_⟩ := tipSet size sub (mem_sdiff.mp ha).1 (priv _ ha)
    have tips (u : Row α) : ∃ x : α, u ∈ M \ D → P u \ u = {x} := by
      by_cases hu : u ∈ M \ D
      · obtain ⟨x,hx⟩ := tipSet size sub (mem_sdiff.mp hu).1 (priv _ hu)
        exact ⟨x,fun _ => hx⟩
      exact ⟨b,fun h' => (hu h').elim⟩
    choose tip eq using tips
    have added (u) (hu : u ∈ M \ D) : tip u ∈ P u \ u := by rw [eq u hu]; simp
    obtain ⟨out,hb,dest,ar⟩ := assignUnequal hk size sub pk mx priv test tip added
      (fun u hu v hv _ _ _ _ _ _ _ _ _ => ⟨single u hu,Or.inl (single v hv)⟩)
    apply byOrientation (by omega : 3 ≤ k) size sub pk mx ds priv out
      (fun u _ => hb u) (fun u _ => dest u)
    intro u hu v hv ne inter touch
    refine ar u hu v hv ne touch ?_
    intro equal
    apply unequal u hu v hv ne inter touch
    rw [eq _ hu,eq _ hv,equal]
  have none (u) (hu : u ∈ M \ D) : False := h ⟨u,hu⟩
  exact byOrientation (by omega : 3 ≤ k) size sub pk mx ds priv (fun _ => ∅)
    (fun u hu => (none u hu).elim) (fun u hu => (none u hu).elim)
    (fun u hu => (none u hu).elim)

/-- Global positivity through two steps suffices for all the local tests. -/
theorem globalStarTests (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (test : Tested k F M) (D : Finset (Row α)) (P : Row α → Row α) :
    StarTests k F M D P := by
  intro u hu v hv w hw _ _ _ _ _
  apply tested_remaining size sub pk test
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact (mem_sdiff.mp hu).1
  · exact (mem_sdiff.mp hv).1
  exact (mem_sdiff.mp hw).1

/-- The zero-exception version. The original maximum packing is single
and relevant private contacts have unequal tips. -/
theorem singleGlobalCover (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M)
    (single : ∀ u ∈ M, Single k F M u (P u))
    (test : Tested k F M) (unequal : UnequalContacts k M P) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) ∧
      ∀ t ∈ F, Hits A t := by
  have h := singleLocalCover hk size sub pk mx (empty_subset _) (P := P)
    (by simpa) (globalStarTests size sub pk test ∅ P) (by simpa)
  simpa using h

end PrivateCover
