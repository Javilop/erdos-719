module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union

public section

/-!
An explicit sufficient condition for the private-step covering inequality.
Only one selected private row per nonexceptional position is required.
The directions can be computed without enumerating the rows to cover.
-/
namespace PrivateCover
open Finset

abbrev Row (α : Type*) := Finset α
variable {α : Type*} [DecidableEq α]

def Touch (k : ℕ) (u v : Row α) : Prop := k ≤ (u ∩ v).card + 1
def Avoid (k : ℕ) (u v : Row α) : Prop := (u ∩ v).card + 2 ≤ k
def Packing (k : ℕ) (M : Finset (Row α)) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, u ≠ v → Avoid k u v

def Maximum (k : ℕ) (F M : Finset (Row α)) : Prop :=
  ∀ R ⊆ F, Packing k R → R.card ≤ M.card

def Private (k : ℕ) (F M : Finset (Row α)) (u p : Row α) : Prop :=
  p ∈ F ∧ p ∉ M ∧ Touch k u p ∧ ∀ v ∈ M, v ≠ u → Avoid k p v

def Hits (A : Finset (Row α)) (t : Row α) : Prop := ∃ g ∈ A, g ⊆ t
def Faces (k : ℕ) (A : Finset (Row α)) : Prop := ∀ g ∈ A, g.card + 1 = k

/-- A direction of the ordered edge uv. If q contains a point
of u outside v, that point is forced. Otherwise use p's points
in u outside v. On a private contact each case costs at most one. -/
def dir (u v p q : Row α) : Row α :=
  if (u \ v) ∩ q = ∅ then (u \ v) ∩ p else (u \ v) ∩ q

/-- Allocate each relevant private contact to at least one endpoint.
The budget counts distinct point labels, allowing repeated use. -/
def Assign (k : ℕ) (I : Finset (Row α)) (P C : Row α → Row α) : Prop :=
  (∀ u ∈ I, (C u).card ≤ k - 3) ∧
  (∀ u ∈ I, ∀ v ∈ I, u ≠ v → (u ∩ v).card + 2 = k → Touch k (P u) (P v) →
    dir u v (P u) (P v) ⊆ C u ∨ dir v u (P v) (P u) ⊆ C v)

def allFaces (u : Row α) := u.image (fun d => u.erase d)

/-- Keep every deletion except the two in j, and buy one face of
the enlarged support in place of those two deletions. -/
def localFaces (u p j : Row α) :=
  insert ((u ∪ p) \ j) ((u \ j).image (fun d => u.erase d))

variable {k : ℕ} {u v t p q j c : Row α} {M F : Finset (Row α)}

theorem flip (h : Avoid k u v) : Avoid k v u := by
  unfold Avoid
  rw [inter_comm]
  exact h

theorem rev (h : Touch k u v) : Touch k v u := by
  unfold Touch
  rw [inter_comm]
  exact h

theorem diffSmall (size : u.card = k) (h : Touch k u v) : (u \ v).card ≤ 1 := by
  have he := card_sdiff_add_card_inter u v
  unfold Touch at h
  omega

theorem dirCard (sp : p.card = k) (sq : q.card = k)
    (pq : Touch k p q) (vq : Touch k v q) : (dir u v p q).card ≤ 1 := by
  unfold dir
  split
  next h =>
    have hs : (u \ v) ∩ p ⊆ p \ q := by
      intro x hx
      obtain ⟨hu, hp⟩ := mem_inter.mp hx
      apply mem_sdiff.mpr
      refine ⟨hp, fun hq => ?_⟩
      have hh := mem_inter.mpr ⟨hu, hq⟩
      rw [h] at hh
      exact notMem_empty _ hh
    exact (card_le_card hs).trans (diffSmall sp pq)
  next =>
    have hs : (u \ v) ∩ q ⊆ q \ v := fun _ h =>
      mem_sdiff.mpr ⟨(mem_inter.mp h).2, (mem_sdiff.mp (mem_inter.mp h).1).2⟩
    exact (card_le_card hs).trans (diffSmall sq (rev vq))

private theorem omitted {x : α} (su : u.card = k) (ut : Touch k u t)
    (hx : x ∈ u) (xt : x ∉ t) : u.erase x ⊆ t := by
  intro y hy
  obtain ⟨ne, hu⟩ := mem_erase.mp hy
  by_contra ht
  exact ne (card_le_one.mp (diffSmall su ut) _ (mem_sdiff.mpr ⟨hu, ht⟩)
    _ (mem_sdiff.mpr ⟨hx, xt⟩))

/-- For two avoiding owners the shared intersection has size k-2
and is contained in the common target. -/
theorem common (st : t.card = k) (ut : Touch k u t) (vt : Touch k v t)
    (uv : Avoid k u v) : (u ∩ v).card + 2 = k ∧ u ∩ v ⊆ t := by
  have hs : (u ∩ t) ∪ (v ∩ t) ⊆ t := union_subset inter_subset_right inter_subset_right
  have hi : (u ∩ t) ∩ (v ∩ t) ⊆ u ∩ v := inter_subset_inter inter_subset_left inter_subset_left
  have b := card_le_card hi
  have a := card_le_card hs
  have he := card_union_add_card_inter (u ∩ t) (v ∩ t)
  unfold Touch at ut vt
  unfold Avoid at uv
  have eq := eq_of_subset_of_card_le hi (by omega)
  refine ⟨by omega, ?_⟩
  rw [← eq]
  exact inter_subset_left.trans inter_subset_right

/-- Two avoiding owners with selected replacements avoiding the target
determine a deletion at each endpoint, without a case split into edge types. -/
theorem forced (su : u.card = k) (sv : v.card = k) (st : t.card = k)
    (uv : Avoid k u v) (up : Touch k u p) (vq : Touch k v q)
    (ut : Touch k u t) (vt : Touch k v t) (pt : Avoid k p t) (qt : Avoid k q t) :
    u \ t ⊆ dir u v p q := by
  intro x hx
  obtain ⟨xu, xt⟩ := mem_sdiff.mp hx
  have xv : x ∉ v := fun h => xt ((common st ut vt uv).2 (mem_inter.mpr ⟨xu, h⟩))
  unfold dir
  split
  next =>
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨xu, xv⟩, ?_⟩
    by_contra xp
    have hs : u ∩ p ⊆ p ∩ t := by
      intro y hy
      obtain ⟨yu, yp⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨yp, omitted su ut xu xt
        (mem_erase.mpr ⟨fun h => xp (h ▸ yp), yu⟩)⟩
    have a := card_le_card hs
    unfold Touch at up
    unfold Avoid at pt
    omega
  next h =>
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨zuv, zq⟩ := mem_inter.mp hz
    obtain ⟨zu, zv⟩ := mem_sdiff.mp zuv
    have zt : z ∉ t := fun h' =>
      zv ((common sv (rev vq) (rev vt) qt).2 (mem_inter.mpr ⟨zq, h'⟩))
    have eq := card_le_one.mp (diffSmall su ut) _ hx _ (mem_sdiff.mpr ⟨zu, zt⟩)
    exact eq.symm ▸ hz

private theorem missing {B : Row α} (su : u.card = k) (ut : Touch k u t)
    (inside : B ⊆ u) (nonempty : B.Nonempty)
    (hn : ¬ Hits (B.image (fun d => u.erase d)) t) :
    ∃ x ∈ u, x ∉ t ∧ x ∉ B := by
  have miss : ¬ u ⊆ t := by
    intro ht
    obtain ⟨b, hb⟩ := nonempty
    exact hn ⟨u.erase b, mem_image_of_mem _ hb, (erase_subset _ _).trans ht⟩
  obtain ⟨x, xu, xt⟩ := not_subset.mp miss
  refine ⟨x, xu, xt, fun xb => ?_⟩
  exact hn ⟨_, mem_image_of_mem _ xb, omitted su ut (inside xb) xt⟩

private theorem allHit (hk : 3 ≤ k) (su : u.card = k) (ut : Touch k u t) :
    Hits (allFaces u) t := by
  by_contra hn
  have h := missing su ut (Subset.refl u) (card_pos.mp (by omega)) hn
  obtain ⟨x, hu, _, hnu⟩ := h
  exact hnu hu

private theorem unpaid (hk : 3 ≤ k) (su : u.card = k) (sp : p.card = k)
    (hj : j ⊆ (u ∩ p) \ c) (sj : j.card = 2)
    (ut : Touch k u t) (hn : ¬ Hits (localFaces u p j) t) :
    Avoid k p t ∧ ¬ u \ t ⊆ c := by
  have ju : j ⊆ u := fun _ h => (mem_inter.mp (mem_sdiff.mp (hj h)).1).1
  have nonempty : (u \ j).Nonempty := by
    have he := card_sdiff_add_card u j
    rw [union_eq_left.mpr ju] at he
    exact card_pos.mp (by omega)
  have miss : ¬ Hits ((u \ j).image (fun d => u.erase d)) t := by
    rintro ⟨g, hg, gs⟩
    exact hn ⟨g, mem_insert_of_mem hg, gs⟩
  obtain ⟨x, xu, xt, n⟩ := missing su ut sdiff_subset nonempty miss
  have xj : x ∈ j := by
    by_contra h
    exact n (mem_sdiff.mpr ⟨xu, h⟩)
  obtain ⟨hxp, xc⟩ := mem_sdiff.mp (hj xj)
  refine ⟨?_, fun hs => xc (hs (mem_sdiff.mpr ⟨xu, xt⟩))⟩
  by_contra hne
  have pt : Touch k p t := by unfold Avoid at hne; unfold Touch; omega
  refine hn ⟨_, mem_insert_self _ _, ?_⟩
  intro y hy
  obtain ⟨hu, yj⟩ := mem_sdiff.mp hy
  have xy : y ≠ x := fun h => yj (h.symm ▸ xj)
  rcases mem_union.mp hu with yu | yp
  · exact omitted su ut xu xt (mem_erase.mpr ⟨xy, yu⟩)
  exact omitted sp pt (mem_inter.mp hxp).2 xt (mem_erase.mpr ⟨xy, yp⟩)

private theorem ordinaryCost (hk : 3 ≤ k) (su : u.card = k) (sp : p.card = k)
    (up : Touch k u p) (ne : u ≠ p) (hj : j ⊆ (u ∩ p) \ c) (sj : j.card = 2) :
    Faces k (localFaces u p j) ∧ (localFaces u p j).card ≤ k-1 := by
  have ju : j ⊆ u := fun _ h => (mem_inter.mp (mem_sdiff.mp (hj h)).1).1
  have hp := card_sdiff_add_card (u ∪ p) j
  rw [union_eq_left.mpr (ju.trans subset_union_left)] at hp
  have hlt : (u ∩ p).card < k := by
    by_contra h
    have eu : u ∩ p = u := eq_of_subset_of_card_le inter_subset_left (by omega)
    have ep : u ∩ p = p := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ne (eu.symm.trans ep)
  have he := card_union_add_card_inter u p
  unfold Touch at up
  constructor
  · intro g hg
    rcases mem_insert.mp hg with rfl | hi
    · omega
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    rw [card_erase_add_one (mem_sdiff.mp hx).1, su]
  have hs := card_sdiff_add_card u j
  rw [union_eq_left.mpr ju] at hs
  have hh := (card_insert_le ((u ∪ p) \ j) ((u \ j).image (fun d => u.erase d))).trans
    (Nat.add_le_add_right card_image_le 1)
  unfold localFaces
  omega

private theorem unionBound {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (I : Finset β) (f : β → Finset γ) (c : ℕ) (bound : ∀ i ∈ I, (f i).card ≤ c) :
    (I.biUnion f).card ≤ I.card * c := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have h := ih (fun x hx => bound x (mem_insert_of_mem hx))
    have g := bound i (mem_insert_self _ _)
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    have a := card_union_le (f i) (I.biUnion f)
    omega

variable {P C : Row α → Row α} {D : Finset (Row α)}

/-- The simultaneous private exchange if a target were unpaid.
All cardinality and packing claims are about the original rows. -/
theorem augment (size : ∀ u ∈ F, u.card = k) (sub : M ⊆ F) (pk : Packing k M)
    (priv : ∀ u ∈ M \ D, Private k F M u (P u)) (plan : Assign k (M \ D) P C)
    (ht : t ∈ F) (miss : ∀ u ∈ M, Touch k u t → u ∈ M \ D ∧
      Avoid k (P u) t ∧ ¬ u \ t ⊆ C u) :
    ∃ R ⊆ F, Packing k R ∧ R.card = M.card + 1 := by
  classical
  let f := fun u => if Touch k u t then P u else u
  have good (u) (hu : u ∈ M) : f u ∈ F ∧ Avoid k (f u) t := by
    by_cases h : Touch k u t
    · simp only [f, ite_eq_left h]
      have m := miss u hu h
      exact ⟨(priv u m.1).1, m.2.1⟩
    simp only [f, ite_eq_right h]
    refine ⟨sub hu, ?_⟩
    unfold Touch at h
    unfold Avoid
    omega
  have sep (u) (hu : u ∈ M) (v) (hv : v ∈ M) (ne : u ≠ v) : Avoid k (f u) (f v) := by
    by_cases h : Touch k u t
    · have a := miss u hu h
      have pu := priv u a.1
      by_cases g : Touch k v t
      · have b := miss v hv g
        have pv := priv v b.1
        simp only [f, ite_eq_left h, ite_eq_left g]
        by_contra fail
        have contact : Touch k (P u) (P v) := by unfold Avoid at fail; unfold Touch; omega
        have uv := pk u hu v hv ne
        have cuv := (common (size _ ht) h g uv).1
        rcases plan.2 u a.1 v b.1 ne cuv contact with left | right
        · exact a.2.2 ((forced (size _ (sub hu)) (size _ (sub hv)) (size _ ht)
            uv pu.2.2.1 pv.2.2.1 h g a.2.1 b.2.1).trans left)
        exact b.2.2 ((forced (size _ (sub hv)) (size _ (sub hu)) (size _ ht)
          (flip uv) pv.2.2.1 pu.2.2.1 g h b.2.1 a.2.1).trans right)
      simp only [f, ite_eq_left h, ite_eq_right g]
      exact pu.2.2.2 v hv ne.symm
    by_cases g : Touch k v t
    · simp only [f, ite_eq_right h, ite_eq_left g]
      exact flip ((priv v (miss v hv g).1).2.2.2 u hu ne)
    simp only [f, ite_eq_right h, ite_eq_right g]
    exact pk u hu v hv ne
  have neq (u v) (hu : u ∈ F) (h : Avoid k u v) : u ≠ v := by
    intro eq
    unfold Avoid at h
    rw [← eq, inter_self, size u hu] at h
    omega
  have inj : Set.InjOn f ↑M := by
    intro u hu v hv he
    by_contra hn
    exact neq _ _ (good u hu).1 (sep u hu v hv hn) he
  have fresh : t ∉ M.image f := by
    intro h
    obtain ⟨u, hu, he⟩ := mem_image.mp h
    exact neq _ _ (good u hu).1 (good u hu).2 he
  refine ⟨insert t (M.image f), insert_subset ht ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    exact (good u hu).1
  · intro p hp q hq hn
    rcases mem_insert.mp hp with rfl | a <;> rcases mem_insert.mp hq with rfl | b
    · exact False.elim (hn rfl)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp b
      exact flip (good v hv).2
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp a
      exact (good u hu).2
    obtain ⟨u, hu, rfl⟩ := mem_image.mp a
    obtain ⟨v, hv, rfl⟩ := mem_image.mp b
    exact sep u hu v hv (fun h => hn (congrArg f h))
  rw [card_insert_of_notMem fresh, card_image_iff.mpr inj]

/-- A direct covering certificate with an exceptional set D.
No assumption on the reachability of other packings is used. -/
theorem cover (hk : 3 ≤ k) (size : ∀ u ∈ F, u.card = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (ds : D ⊆ M)
    (priv : ∀ u ∈ M \ D, Private k F M u (P u)) (plan : Assign k (M \ D) P C) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) + D.card ∧
      ∀ t ∈ F, Hits A t := by
  classical
  let I := M \ D
  have mi : I ⊆ M := sdiff_subset
  have choosePair (u : Row α) : ∃ j : Row α, u ∈ I →
      j ⊆ (u ∩ P u) \ C u ∧ j.card = 2 := by
    by_cases hu : u ∈ I
    · have b := plan.1 u hu
      have a := (priv u hu).2.2.1
      unfold Touch at a
      have hd := card_sdiff_add_card_inter (u ∩ P u) (C u)
      have hd' := card_le_card (inter_subset_right :
        (u ∩ P u) ∩ C u ⊆ C u)
      obtain ⟨j, hj, hs⟩ := exists_subset_card_eq
        (by omega : 2 ≤ ((u ∩ P u) \ C u).card)
      exact ⟨j, fun _ => ⟨hj, hs⟩⟩
    exact ⟨∅, fun h => False.elim (hu h)⟩
  choose J pair using choosePair
  let B := fun u => localFaces u (P u) (J u)
  have cost (u) (hu : u ∈ I) : Faces k (B u) ∧ (B u).card ≤ k-1 := by
    have hp := priv u hu
    exact ordinaryCost hk (size _ (sub (mi hu))) (size _ hp.1) hp.2.2.1
      (fun he => hp.2.1 (he ▸ mi hu)) (pair u hu).1 (pair u hu).2
  let A := D.biUnion allFaces ∪ I.biUnion B
  refine ⟨A, ?_, ?_, ?_⟩
  · intro g hg
    rcases mem_union.mp hg with hd | hi
    · obtain ⟨u, hu, hh⟩ := mem_biUnion.mp hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hh
      rw [card_erase_add_one hx, size u (sub (ds hu))]
    obtain ⟨u, hu, hh⟩ := mem_biUnion.mp hi
    exact (cost u hu).1 g hh
  · have c1 := unionBound D allFaces k (fun u hu => card_image_le.trans (size u (sub (ds hu))).le)
    have c2 := unionBound I B (k-1) (fun u hu => (cost u hu).2)
    have hc : I.card + D.card = M.card := by
      unfold I
      rw [card_sdiff_add_card, union_eq_left.mpr ds]
    have he : D.card * (k-1) + D.card = D.card * k := by
      rw [← Nat.mul_succ, show (k-1).succ = k by omega]
    apply (card_union_le _ _).trans
    rw [← hc, Nat.add_mul]
    omega
  intro t ht
  by_contra hn
  have miss (u) (hu : u ∈ M) (h : Touch k u t) :
      u ∈ M \ D ∧ Avoid k (P u) t ∧ ¬ u \ t ⊆ C u := by
    by_cases hd : u ∈ D
    · obtain ⟨g, hg, gs⟩ := allHit hk (size _ (sub hu)) h
      exact False.elim (hn ⟨g, mem_union_left _ (mem_biUnion.mpr ⟨u, hd, hg⟩), gs⟩)
    have hi : u ∈ I := mem_sdiff.mpr ⟨hu, hd⟩
    refine ⟨hi, unpaid hk (size _ (sub hu)) (size _ (priv u hi).1)
      (pair u hi).1 (pair u hi).2 h ?_⟩
    rintro ⟨g, hg, gs⟩
    exact hn ⟨g, mem_union_right _ (mem_biUnion.mpr ⟨u, hi, hg⟩), gs⟩
  obtain ⟨R, hr, hp, hc⟩ := augment size sub pk priv plan ht miss
  have upper := mx R hr hp
  omega

/-- In particular, bounded outdegree suffices, as an ordered contact
contributes at most one label. -/
theorem byOrientation (hk : 3 ≤ k) (size : ∀ u ∈ F, u.card = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M) (ds : D ⊆ M)
    (priv : ∀ u ∈ M \ D, Private k F M u (P u))
    (arrows : Row α → Finset (Row α))
    (degree : ∀ u ∈ M \ D, (arrows u).card ≤ k-3)
    (dest : ∀ u ∈ M \ D, ∀ v ∈ arrows u, v ∈ M \ D ∧ Touch k (P u) (P v))
    (orient : ∀ u ∈ M \ D, ∀ v ∈ M \ D, u ≠ v → (u ∩ v).card + 2 = k →
      Touch k (P u) (P v) → v ∈ arrows u ∨ u ∈ arrows v) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) + D.card ∧
      ∀ t ∈ F, Hits A t := by
  let C := fun u => (arrows u).biUnion (fun v => dir u v (P u) (P v))
  apply cover hk size sub pk mx ds priv (C := C)
  constructor
  · intro u hu
    have hc := unionBound (arrows u) (fun v => dir u v (P u) (P v)) 1 (by
      intro v hv
      have h := dest u hu v hv
      exact dirCard (size _ (priv u hu).1) (size _ (priv v h.1).1) h.2 (priv v h.1).2.2.1)
    rw [Nat.mul_one] at hc
    exact hc.trans (degree u hu)
  intro u hu v hv ne inter contact
  rcases orient u hu v hv ne inter contact with left | right
  · exact Or.inl (fun _ hx => mem_biUnion.mpr ⟨v, left, hx⟩)
  exact Or.inr (fun _ hx => mem_biUnion.mpr ⟨u, right, hx⟩)

end PrivateCover

/-! Row-dependent directions and pooled purchases, including rank three. -/
namespace PrivateCover
open Finset
variable {α : Type*} [DecidableEq α] {k : ℕ} {F M : Finset (Row α)} {t : Row α}

def Options (k : ℕ) (F M : Finset (Row α)) (t : Row α) (P : Row α → Row α) : Prop :=
  ∀ u ∈ M, Touch k u t → Private k F M u (P u) ∧ Avoid k (P u) t

def Collision (k : ℕ) (M : Finset (Row α)) (t : Row α) (P : Row α → Row α)
    (u v : Row α) : Prop :=
  u ∈ M ∧ v ∈ M ∧ u ≠ v ∧ Touch k u t ∧ Touch k v t ∧ Touch k (P u) (P v)

/-- Rich options may be chosen afresh at each target. Only a single pair
of selected options has to collide. -/
theorem inevitable (size : ∀ u ∈ F, u.card = k) (sub : M ⊆ F) (pk : Packing k M)
    (mx : Maximum k F M) (ht : t ∈ F) {P : Row α → Row α} (op : Options k F M t P) :
    ∃ u v, Collision k M t P u v := by
  classical
  by_contra ng
  let D := M.filter (fun u => ¬ Touch k u t)
  have own (u) : u ∈ M \ D ↔ u ∈ M ∧ Touch k u t := by by_cases h : u ∈ M <;> simp [D,h]
  have plan : Assign k (M \ D) P (fun _ => ∅) := by
    refine ⟨by simp,?_⟩
    intro u hu v hv ne _ ct
    obtain ⟨um,ut⟩ := (own _).mp hu
    obtain ⟨vm,vt⟩ := (own _).mp hv
    exact False.elim (ng ⟨u,v,um,vm,ne,ut,vt,ct⟩)
  obtain ⟨R,rs,rp,rc⟩ := augment size sub pk (fun u hu =>
    (op u ((own _).mp hu).1 ((own _).mp hu).2).1) plan ht (by
      intro u hu ut
      have h := op _ hu ut
      refine ⟨(own _).mpr ⟨hu,ut⟩,h.2,?_⟩
      intro he
      have eq := eq_of_subset_of_card_le
        (show u ⊆ t from fun z hz => by
          by_contra zn
          exact notMem_empty z (he (mem_sdiff.mpr ⟨hz,zn⟩)))
        (by rw [size _ (sub hu),size _ ht])
      have a := rev h.1.2.2.1
      have b := h.2
      rw [← eq] at b
      unfold Touch at a
      unfold Avoid at b
      omega)
  have := mx _ rs rp
  omega

/-- Fixed purchases B cover base, internal and other discharged requests.
For each remaining row, one *ordered* collision must have its direction
paid from A. Both choices and the pair can depend on the target. -/
theorem pooledCover (size : ∀ u ∈ F, u.card = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M)
    (A B : Finset (Row α)) (base : B ⊆ A)
    (select : ∀ t ∈ F, ¬ Hits B t → ∃ P, Options k F M t P ∧
      ((∃ u v, Collision k M t P u v) →
        ∃ u v, Collision k M t P u v ∧ ∀ d ∈ dir u v (P u) (P v), u.erase d ∈ A)) :
    ∀ t ∈ F, Hits A t := by
  intro t ht
  by_cases hb : Hits B t
  · obtain ⟨g,hg,gs⟩ := hb
    exact ⟨g,base hg,gs⟩
  obtain ⟨P,op,chooseEdge⟩ := select t ht hb
  obtain ⟨u,v,⟨um,vm,ne,ut,vt,_⟩,paid⟩ := chooseEdge (inevitable size sub pk mx ht op)
  have pu := op u um ut
  have pv := op v vm vt
  have su := size _ (sub um)
  have st := size _ ht
  have d := forced su (size _ (sub vm)) st (pk _ um _ vm ne) pu.1.2.2.1 pv.1.2.2.1
    ut vt pu.2 pv.2
  obtain ⟨z,hz⟩ := not_subset.mp (show ¬ u ⊆ t by
    intro hs
    have eq := eq_of_subset_of_card_le hs (by rw [su,st])
    have a := rev pu.1.2.2.1
    have b := pu.2
    rw [← eq] at b
    unfold Touch at a
    unfold Avoid at b
    omega)
  have zz := mem_sdiff.mpr hz
  refine ⟨_,paid z (d zz),?_⟩
  intro w hw
  obtain ⟨wn,wu⟩ := mem_erase.mp hw
  by_contra wt
  exact wn (card_le_one.mp (diffSmall su ut) _ (mem_sdiff.mpr ⟨wu,wt⟩) _ zz)

end PrivateCover

/-! Private representatives with distinct tips need no direction hypothesis. -/
namespace PrivateCover
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem slots (V : Finset β) (labels : β → Finset α) (b : ℕ)
    (bound : ∀ i ∈ V, (labels i).card ≤ b) :
    (V.biUnion fun i => ({i} : Finset β) ×ˢ labels i).card ≤ V.card * b := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    have h := ih (fun x hx => bound x (mem_insert_of_mem hx))
    have g := bound i (mem_insert_self _ _)
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    apply (card_union_le _ _).trans
    rw [card_product,card_singleton,one_mul]
    omega

/-- Distinct labels on neighbours and at most 2b labels per vertex suffice
for a choice of one paying endpoint per edge with budget b. -/
private theorem orient (V : Finset β) (a : β → β → Prop) (sym : ∀ u v, a u v → a v u)
    (b : ℕ) (key : β → α) (labels : β → Finset α)
    (bound : ∀ i ∈ V, (labels i).card ≤ 2*b)
    (ok : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → a i j → key j ∈ labels i)
    (inj : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V, i ≠ j → i ≠ l → a i j → a i l →
      key j = key l → j = l) :
    ∃ out : β → Finset β, (∀ i, (out i).card ≤ b) ∧
      (∀ i, ∀ j ∈ out i, j ∈ V ∧ a i j) ∧
      (∀ i ∈ V, ∀ j ∈ V, i ≠ j → a i j → j ∈ out i ∨ i ∈ out j) := by
  classical
  let E := V.powerset.filter fun e => ∃ u v, e = {u,v} ∧ u ≠ v ∧ a u v
  have ends (e : E) : ∃ u v, e.val = {u,v} ∧ u ≠ v ∧ a u v :=
    (mem_filter.mp e.property).2
  choose L R pair using ends
  let incident := fun e : E => e.val ×ˢ range b
  have inside (e : E) : e.val ⊆ V := mem_powerset.mp (mem_filter.mp e.property).1
  let src := fun p : E × Bool => if p.2 then L p.1 else R p.1
  let dst := fun p : E × Bool => if p.2 then R p.1 else L p.1
  have edge (p : E × Bool) : p.1.val = {src p,dst p} ∧
      src p ≠ dst p ∧ a (src p) (dst p) := by
    obtain ⟨e,_|_⟩ := p
    · simpa [src,dst] using
        (show e.val = {R e,L e} ∧ R e ≠ L e ∧ a (R e) (L e) from
          ⟨(pair e).1.trans (pair_comm _ _),Ne.symm (pair e).2.1,sym _ _ (pair e).2.2⟩)
    simpa [src,dst] using pair e
  have start (p) : src p ∈ p.1.val := by rw [(edge p).1]; simp
  have stop (p) : dst p ∈ p.1.val := by rw [(edge p).1]; simp
  have code : Function.Injective (fun p : E × Bool => (src p,key (dst p))) := by
    intro p q eq
    obtain ⟨x,y⟩ := Prod.mk.inj eq
    have z := inj _ (inside _ (start p)) _ (inside p.1 (stop p)) _ (inside q.1 (stop q))
      (edge p).2.1 (by rw [x];exact (edge q).2.1) (edge p).2.2 (by rw [x];exact (edge q).2.2) y
    have same : p.1 = q.1 := Subtype.ext (by rw [(edge p).1,(edge q).1,x,z])
    obtain ⟨e,l⟩ := p
    obtain ⟨f,r⟩ := q
    change e = f at same
    subst f
    cases l <;> cases r <;> simp [src,(pair e).2.1,Ne.symm (pair e).2.1] at x ⊢
  obtain ⟨f,fi,member⟩ := (all_card_le_biUnion_card_iff_existsInjective' incident).mp (by
    intro S
    let W := S.biUnion (fun e => e.val)
    have ws : W ⊆ V := by
      intro i hi
      obtain ⟨e,_,h⟩ := mem_biUnion.mp hi
      exact inside _ h
    have le : ((S ×ˢ (univ : Finset Bool)).image fun p => (src p,key (dst p))) ⊆
        W.biUnion (fun i => ({i} : Finset β) ×ˢ labels i) := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      have st : src p ∈ W := mem_biUnion.mpr ⟨_,(mem_product.mp hp).1,start p⟩
      exact mem_biUnion.mpr ⟨_,st,mem_product.mpr ⟨mem_singleton_self _,
        ok _ (ws st) _ (inside _ (stop p)) (edge p).2.1 (edge p).2.2⟩⟩
    have count := (card_le_card le).trans (slots W labels _ (fun i h => bound i (ws h)))
    rw [card_image_of_injective _ code, card_product, show (univ : Finset Bool).card = 2 by
      decide, mul_left_comm] at count
    have eq : S.biUnion incident = W ×ˢ range b := by
      ext p
      simp [incident,W,← exists_and_right,and_assoc]
    rw [eq,card_product,card_range]
    omega)
  let pick := fun i => E.attach.filter (fun e => (f e).1 = i)
  let opp := fun e : E => if (f e).1 = L e then R e else L e
  have ep (e) : (f e).1 = L e ∨ (f e).1 = R e := by
    have := (mem_product.mp (member e)).1
    simpa only [(pair e).1,mem_insert,mem_singleton] using this
  have orientE (e) : e.val = {(f e).1,opp e} ∧ a (f e).1 (opp e) := by
    rcases ep e with h|h
    · simpa [opp,h] using And.intro (pair e).1 (pair e).2.2
    simpa [opp,h,Ne.symm (pair e).2.1] using And.intro
      ((pair e).1.trans (pair_comm _ _)) (sym _ _ (pair e).2.2)
  refine ⟨fun i => (pick i).image opp,?_,?_,?_⟩
  · intro i
    apply card_image_le.trans
    have le : (pick i).card ≤ (range b).card := by
      apply card_le_card_of_injOn (fun e => (f e).2)
      · intro e _
        exact (mem_product.mp (member e)).2
      intro e he g hg h
      exact fi (Prod.ext (((mem_filter.mp he).2).trans (mem_filter.mp hg).2.symm) h)
    rwa [card_range] at le
  · intro i j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact ⟨inside _ (by rw [(orientE e).1];simp), (mem_filter.mp he).2 ▸ (orientE e).2⟩
  intro i hi j hj ne ij
  let e : E := ⟨{i,j},mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi
    (singleton_subset_iff.mpr hj)),i,j,rfl,ne,ij⟩⟩
  have eq := (orientE e).1
  change ({i,j} : Finset β) = _ at eq
  have hu : i ∈ ({(f e).1,opp e} : Finset β) := by rw [← eq];simp
  have hv : j ∈ ({(f e).1,opp e} : Finset β) := by rw [← eq];simp
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with u|u <;> rcases hv with v|v
  · exact False.elim (ne (u.trans v.symm))
  · exact Or.inl (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_attach _ _,u.symm⟩,v.symm⟩)
  · exact Or.inr (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_attach _ _,v.symm⟩,u.symm⟩)
  exact False.elim (ne (u.trans v.symm))

/-- The subgraph with unequal tips is orientable at the payment
budget. The only extra hypothesis here is local distinctness on its stars. -/
theorem typeA {k : ℕ} {F M : Finset (Row α)} (hk : 5 ≤ k)
    (size : ∀ u ∈ F, u.card = k) (P : Row α → Row α)
    (priv : ∀ u ∈ M, Private k F M u (P u))
    (tip : Row α → α) (added : ∀ u ∈ M, tip u ∈ P u \ u)
    (localTips : ∀ u ∈ M, ∀ v ∈ M, ∀ w ∈ M, u ≠ v → u ≠ w →
      Touch k (P u) (P v) → Touch k (P u) (P w) →
      tip u ≠ tip v → tip v = tip w → v = w) :
    ∃ out : Row α → Finset (Row α), (∀ u, (out u).card ≤ k-3) ∧
      (∀ u, ∀ v ∈ out u, v ∈ M ∧ Touch k (P u) (P v)) ∧
      (∀ u ∈ M, ∀ v ∈ M, u ≠ v → Touch k (P u) (P v) → tip u ≠ tip v →
        v ∈ out u ∨ u ∈ out v) := by
  let labels := fun u => (P u).erase (tip u)
  have bound (u) (hu : u ∈ M) : (labels u).card ≤ 2*(k-3) := by
    have := card_erase_add_one (mem_sdiff.mp (added u hu)).1
    rw [size _ (priv u hu).1] at this
    unfold labels
    omega
  have ok (u) (hu : u ∈ M) (v) (hv : v ∈ M) (ne : u ≠ v)
      (both : Touch k (P u) (P v) ∧ tip u ≠ tip v) : tip v ∈ labels u := by
    obtain ⟨ct,diff⟩ := both
    refine mem_erase.mpr ⟨Ne.symm diff,?_⟩
    by_contra ng
    have le : P u ∩ P v ⊆ P u ∩ v := by
      intro x hx
      obtain ⟨xu,xv⟩ := mem_inter.mp hx
      refine mem_inter.mpr ⟨xu,?_⟩
      by_contra nh
      have eq := card_le_one.mp (diffSmall (size _ (priv v hv).1)
        (rev (priv v hv).2.2.1)) x (mem_sdiff.mpr ⟨xv,nh⟩) _ (added v hv)
      exact ng (eq ▸ xu)
    have h := (priv u hu).2.2.2 v hv ne.symm
    have := card_le_card le
    unfold Touch at ct
    unfold Avoid at h
    omega
  obtain ⟨out,hb,dest,ar⟩ := orient M (fun u v => Touch k (P u) (P v) ∧ tip u ≠ tip v)
    (fun _ _ h => ⟨rev h.1,Ne.symm h.2⟩) (k-3) tip labels bound ok
    (fun u hu v hv w hw ne dv c d => localTips u hu v hv w hw ne dv c.1 d.1 c.2)
  exact ⟨out,hb,fun u v hv => ⟨(dest u v hv).1,(dest u v hv).2.1⟩,
    fun u hu v hv ne c d => ar u hu v hv ne ⟨c,d⟩⟩

/-- The selected private rows may be arbitrary provided their added
points are pairwise distinct. Rich positions are allowed. -/
theorem distinctTips {k : ℕ} {F M : Finset (Row α)} (hk : 5 ≤ k)
    (size : ∀ u ∈ F, u.card = k) (sub : M ⊆ F)
    (pk : Packing k M) (mx : Maximum k F M)
    (P : Row α → Row α) (priv : ∀ u ∈ M, Private k F M u (P u))
    (tip : Row α → α) (added : ∀ u ∈ M, tip u ∈ P u \ u)
    (diff : Set.InjOn tip ↑M) :
    ∃ A : Finset (Row α), Faces k A ∧ A.card ≤ M.card * (k-1) ∧
      ∀ t ∈ F, Hits A t := by
  obtain ⟨out,hb,dest,ar⟩ := typeA hk size P priv tip added
    (fun _ _ _ hv _ hw _ _ _ _ _ => diff hv hw)
  have q := byOrientation (by omega : 3 ≤ k) size sub pk mx (empty_subset _)
    (P := P) (by simpa) out (fun u _ => hb u) (by simpa using
      (show ∀ u ∈ M, ∀ v ∈ out u, v ∈ M ∧ Touch k (P u) (P v) from
        fun u _ => dest u))
    (by
      intro u hu v hv ne _ ct
      exact ar u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 ne ct
        (fun h => ne (diff (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 h)))
  simpa using q

end PrivateCover
