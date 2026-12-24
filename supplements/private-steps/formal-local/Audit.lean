import PeelCover

/-!
Independent signatures for the new statements. The proof modules
do not import this client.
-/

open Finset PrivateCover
namespace CheckPrivate
set_option autoImplicit false
-- Keep restrictions opaque when comparing the frozen sets.
attribute [local irreducible] remaining

variable {α : Type*} [DecidableEq α] {k : ℕ}
variable {F M I J D : Finset (Row α)} {P C : Row α → Row α}
variable {u v w p q r : Row α}

theorem tested (h : Tested k F M) :
    Positive k F M ∧ ∀ u ∈ M, ∀ p, Private k F M u p →
    Positive k F (insert p (M.erase u)) ∧ ∀ v ∈ insert p (M.erase u), ∀ q,
    Private k F (insert p (M.erase u)) v q →
    Positive k F (insert q ((insert p (M.erase u)).erase v)) :=
  h

theorem single (h : Single k F M u p) :
    Private k F M u p ∧ (∀ t, Private k F M u t → t = p) :=
  h

theorem inheritTest (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (test : Tested k F M) (hi : I ⊆ M) :
    Tested k (remaining k F (M \ I)) I :=
  tested_remaining size sub pk test hi

theorem inheritPacking (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (hi : I ⊆ M) :
    Maximum k (remaining k F (M \ I)) I :=
  maximum_remaining size sub pk mx hi

theorem onThree (size : ∀ a ∈ F, #a = k)
    (hu : u ∈ F) (hv : v ∈ F) (hw : w ∈ F)
    (mx : Maximum k F {u,v,w}) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (pk : Packing k {u,v,w}) (test : Tested k F {u,v,w})
    (hp : Single k F {u,v,w} u p) (hq : Private k F {u,v,w} v q)
    (hr : Single k F {u,v,w} w r) (pq : Touch k p q) (pr : Touch k p r)
    {e f : α} (ep : e ∈ p \ u) (fq : f ∈ q \ v) (fr : f ∈ r \ w) (ef : e ≠ f) : False :=
  equalTipForbidden size hu hv hw mx uv uw vw pk test hp hq hr pq pr ep fq fr ef

theorem onFamily (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M)
    (hu : u ∈ M) (hv : v ∈ M) (hw : w ∈ M) (uv : u ≠ v) (uw : u ≠ w)
    (hp : Single k F M u p) (hq : Private k F M v q) (hr : Single k F M w r)
    (pq : Touch k p q) (pr : Touch k p r)
    (test : Tested k (remaining k F (M \ {u,v,w})) {u,v,w})
    {e f : α} (ep : e ∈ p \ u) (fq : f ∈ q \ v) (fr : f ∈ r \ w) (ef : e ≠ f) : v = w :=
  restrictedStar size sub pk mx hu hv hw uv uw hp hq hr pq pr test ep fq fr ef

theorem global (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M)
    (all : ∀ u ∈ M, Single k F M u (P u))
    (test : Tested k F M)
    (unequal : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → #(u ∩ v) + 2 = k →
      Touch k (P u) (P v) → P u \ u ≠ P v \ v) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) ∧ ∀ t ∈ F, Hits A t :=
  singleGlobalCover hk size sub pk mx all test unequal

theorem withExceptions (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (ds : D ⊆ M)
    (all : ∀ u ∈ M \ D, Single k F M u (P u))
    (test : ∀ u ∈ M \ D, ∀ v ∈ M \ D, ∀ w ∈ M \ D, u ≠ v → u ≠ w → v ≠ w →
      Touch k (P u) (P v) → Touch k (P u) (P w) →
      Tested k (remaining k F (M \ {u,v,w})) {u,v,w})
    (unequal : UnequalContacts k (M \ D) P) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) + D.card ∧ ∀ t ∈ F, Hits A t :=
  singleLocalCover hk size sub pk mx ds all test unequal

theorem matching (size : ∀ a ∈ F, #a = 3) (sub : M ⊆ F) (pk : Packing 3 M)
    (inc : I ⊆ M) (priv : ∀ a ∈ I, Private 3 F M a (P a))
    (unequal : UnequalContacts 3 I P) (uv : Relevant 3 I P u v) (uw : Relevant 3 I P u w) :
    v = w :=
  tripleMatching size sub pk inc priv unequal uv uw

theorem rankThree (size : ∀ a ∈ F, #a = 3) (sub : M ⊆ F)
    (pk : Packing 3 M) (mx : Maximum 3 F M)
    (priv : ∀ u ∈ M, Private 3 F M u (P u))
    (unequal : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → #(u ∩ v) + 2 = 3 →
      Touch 3 (P u) (P v) → P u \ u ≠ P v \ v) :
    ∃ A : Finset (Row α), Faces 3 A ∧ A.card ≤ 2*M.card ∧ ∀ t ∈ F, Hits A t :=
  tripleGlobal size sub pk mx priv unequal

theorem threeWithExceptions (size : ∀ a ∈ F, #a = 3) (sub : M ⊆ F)
    (pk : Packing 3 M) (mx : Maximum 3 F M) (ds : D ⊆ M)
    (priv : ∀ u ∈ M \ D, Private 3 F M u (P u))
    (unequal : UnequalContacts 3 (M \ D) P) :
    ∃ A : Finset (Row α), Faces 3 A ∧ A.card ≤ 2*M.card + D.card ∧ ∀ t ∈ F, Hits A t :=
  tripleCover size sub pk mx ds priv unequal

theorem remove (seq : Peel k P I J) (plan : Assign k J P C) :
    ∃ B, Assign k I P B :=
  seq.extend plan

theorem peeled (hk : 5 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (ds : D ⊆ M)
    (priv : ∀ a ∈ M \ D, Private k F M a (P a)) (seq : Peel k P (M \ D) J)
    (all : ∀ a ∈ J, Single k F M a (P a))
    (unequal : UnequalContacts k J P) (tests : StarTests k F M (M \ J) P) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) + D.card ∧ ∀ t ∈ F, Hits A t :=
  peeledLocal hk size sub pk mx ds priv seq all unequal tests

theorem allRemoved (hk : 3 ≤ k) (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (ds : D ⊆ M)
    (priv : ∀ a ∈ M \ D, Private k F M a (P a)) (seq : Peel k P (M \ D) ∅) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) + D.card ∧ ∀ t ∈ F, Hits A t :=
  fullyPeeled hk size sub pk mx ds priv seq

end CheckPrivate

#print axioms PrivateCover.flip
#print axioms PrivateCover.rev
#print axioms PrivateCover.diffSmall
#print axioms PrivateCover.dirCard
#print axioms PrivateCover.common
#print axioms PrivateCover.forced
#print axioms PrivateCover.augment
#print axioms PrivateCover.cover
#print axioms PrivateCover.byOrientation
#print axioms PrivateCover.inevitable
#print axioms PrivateCover.pooledCover
#print axioms PrivateCover.typeA
#print axioms PrivateCover.distinctTips

#print axioms PrivateCover.contactTip
#print axioms PrivateCover.armForm
#print axioms PrivateCover.armSeparation

#print axioms PrivateCover.starCounts

#print axioms PrivateCover.avoids_ne
#print axioms PrivateCover.equalTipForbidden

#print axioms PrivateCover.mem_remaining
#print axioms PrivateCover.private_remaining
#print axioms PrivateCover.maximum_remaining
#print axioms PrivateCover.tested_remaining
#print axioms PrivateCover.restrictedStar

#print axioms PrivateCover.localTipsFromTests
#print axioms PrivateCover.assignUnequal
#print axioms PrivateCover.singleLocalCover
#print axioms PrivateCover.globalStarTests
#print axioms PrivateCover.singleGlobalCover

#print axioms PrivateCover.Relevant.swap
#print axioms PrivateCover.privateShape
#print axioms PrivateCover.unequalGeometry
#print axioms PrivateCover.tripleMatching

#print axioms PrivateCover.triplePlan
#print axioms PrivateCover.tripleMiss

#print axioms PrivateCover.tripleCover
#print axioms PrivateCover.tripleGlobal

#print axioms PrivateCover.Peel.subset
#print axioms PrivateCover.Peel.extend
#print axioms PrivateCover.assignmentAfterTests
#print axioms PrivateCover.peeledCover
#print axioms PrivateCover.peeledLocal
#print axioms PrivateCover.peeledGlobal
#print axioms PrivateCover.fullyPeeled
