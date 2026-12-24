module

public import StarCover
import all PrivateDirections

@[expose] public section

/-!
# Rank three and contacts with unequal tips

Every relevant neighbour of u contains the deleted point and
the added point of u. Two such neighbours would share a pair.
Thus the relevant edges form a matching.
-/

namespace PrivateCover
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {F M I : Finset (Row α)} {P : Row α → Row α}
variable {u v w p q t : Row α} {k : ℕ}

/-- An edge that could occur between two owners of a common target. -/
def Relevant (k : ℕ) (I : Finset (Row α)) (P : Row α → Row α) (u v : Row α) : Prop :=
  u ∈ I ∧ v ∈ I ∧ u ≠ v ∧ #(u ∩ v) + 2 = k ∧ Touch k (P u) (P v)

theorem Relevant.swap (h : Relevant k I P u v) : Relevant k I P v u :=
  ⟨h.2.1,h.1,h.2.2.1.symm,by rw [inter_comm];exact h.2.2.2.1,rev h.2.2.2.2⟩

/-- The two points exchanged in a private change. -/
def exchangePair (u p : Row α) := (u \ p) ∪ (p \ u)

theorem privateShape (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (hu : u ∈ M) (hp : Private k F M u p) :
    #(u ∩ p) + 1 = k ∧ #(exchangePair u p) = 2 ∧
    ∃ d e, u \ p = {d} ∧ p \ u = {e} ∧ d ≠ e := by
  have su := size _ (sub hu)
  have sp := size _ hp.1
  have ne : u ≠ p := fun h => hp.2.1 (h ▸ hu)
  have hn : #(u ∩ p) < k := by
    by_contra ng
    have hu' := eq_of_subset_of_card_le inter_subset_left (s := u ∩ p) (by omega)
    have hp' := eq_of_subset_of_card_le inter_subset_right (s := u ∩ p) (by omega)
    exact ne (hu'.symm.trans hp')
  have ct := hp.2.2.1
  unfold Touch at ct
  have left := card_sdiff_add_card_inter u p
  have right := card_sdiff_add_card_inter p u
  rw [inter_comm p u] at right
  obtain ⟨d,hd⟩ := card_eq_one.mp (show #(u \ p) = 1 by omega)
  obtain ⟨e,he⟩ := card_eq_one.mp (show #(p \ u) = 1 by omega)
  have du := (mem_sdiff.mp (show d ∈ u \ p by rw [hd]; simp)).1
  have eu := (mem_sdiff.mp (show e ∈ p \ u by rw [he]; simp)).2
  have de : d ≠ e := fun h => eu (h ▸ du)
  exact ⟨by omega,by simp [exchangePair,hd,he,de],d,e,hd,he,de⟩

/-- The direction paid by u is the neighbour's added point. The
default purchase at v contains that point and u's deleted point. -/
theorem unequalGeometry (size : ∀ a ∈ F, #a = k) (sub : M ⊆ F)
    (inc : I ⊆ M) (priv : ∀ a ∈ I, Private k F M a (P a))
    (unequal : UnequalContacts k I P) (edge : Relevant k I P u v) :
    exchangePair u (P u) ⊆ v ∧
    ∃ f ∈ u ∩ P u, P v \ v = {f} ∧ dir u v (P u) (P v) ⊆ {f} ∧
      exchangePair v (P v) = (u \ P u) ∪ {f} := by
  obtain ⟨hu,hv,uv,inter,ct⟩ := edge
  have hp := priv u hu
  have hq := priv v hv
  obtain ⟨_,_,d,e,hd,he,_⟩ := privateShape size sub (inc hu) hp
  obtain ⟨_,_,_,f,_,hf,_⟩ := privateShape size sub (inc hv) hq
  have ef : e ≠ f := by
    intro eq
    exact unequal u hu v hv uv inter ct (he.trans (eq ▸ hf.symm))
  have dm : d ∈ u \ P u := by rw [hd];simp
  have em : e ∈ P u \ u := by rw [he];simp
  have fm : f ∈ P v \ v := by rw [hf];simp
  have sp := size _ hp.1
  have sv := size _ (sub (inc hv))
  have uq := flip (hq.2.2.2 u (inc hu) uv)
  obtain ⟨fu,dv,h,c,arm⟩ := armForm (size _ (sub (inc hu))) sv sp (size _ hq.1)
    inter hp.2.2.1 hq.2.2.1 ct uq (hp.2.2.2 v (inc hv) uv.symm) dm em fm ef
  have ev := (mem_sdiff.mp (show e ∈ v \ u by rw [arm.addV]; simp)).1
  have dq : d ∉ P v := fun hq' => (mem_sdiff.mp dm).2
    ((common sp hp.2.2.1 (rev ct) uq).2 (mem_inter.mpr ⟨(mem_sdiff.mp dm).1,hq'⟩))
  have drop : v \ P v = {d} := by
    ext z
    exact ⟨fun hz => mem_singleton.mpr (card_le_one.mp (diffSmall sv hq.2.2.1) z hz d
      (mem_sdiff.mpr ⟨dv,dq⟩)), fun hz => (mem_singleton.mp hz).symm ▸ mem_sdiff.mpr ⟨dv,dq⟩⟩
  refine ⟨?_,f,fu,hf,?_,by rw [exchangePair,drop,hf,hd]⟩
  · rw [exchangePair,hd,he]
    exact union_subset (singleton_subset_iff.mpr dv) (singleton_subset_iff.mpr ev)
  have fin : f ∈ (u \ v) ∩ P v := mem_inter.mpr
    ⟨mem_sdiff.mpr ⟨(mem_inter.mp fu).1,(mem_sdiff.mp fm).2⟩,(mem_sdiff.mp fm).1⟩
  rw [dir,ite_eq_right (nonempty_iff_ne_empty.mp ⟨f,fin⟩),← hf]
  intro z hz
  exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2,(mem_sdiff.mp (mem_inter.mp hz).1).2⟩

/-- The relevant graph is a matching in rank three. No step test
or restriction to single positions is needed. -/
theorem tripleMatching (size : ∀ a ∈ F, #a = 3) (sub : M ⊆ F) (pk : Packing 3 M)
    (inc : I ⊆ M) (priv : ∀ a ∈ I, Private 3 F M a (P a))
    (unequal : UnequalContacts 3 I P) (uv : Relevant 3 I P u v) (uw : Relevant 3 I P u w) :
    v = w := by
  by_contra vw
  have hav := (unequalGeometry size sub inc priv unequal uv).1
  have haw := (unequalGeometry size sub inc priv unequal uw).1
  have card := (privateShape size sub (inc uv.1) (priv u uv.1)).2.1
  have both := card_le_card (subset_inter hav haw)
  have bad := pk _ (inc uv.2.1) _ (inc uw.2.1) vw
  unfold Avoid at bad
  omega

end PrivateCover
