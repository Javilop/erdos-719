module

public import PrivateDirections
import all PrivateDirections

@[expose] public section

/-!
# An equal-label star

Two contacts with the same neighbour tip force a diagram on seven
distinguished points. Intersection counts below keep all other points
in the ambient set. No enumeration or rank reduction is needed.
-/

namespace PrivateCover
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
variable {u v w p q r x y t : Row α} {d e f h i b c : α}

private theorem uniquePoint {u v : Row α} (hu : #u = k) (tuv : Touch k u v)
    {a : α} (ha : a ∈ u \ v) : u \ v = {a} := by
  ext z
  exact ⟨fun hz => mem_singleton.mpr (card_le_one.mp (diffSmall hu tuv) z hz a ha),
    fun hz => (mem_singleton.mp hz).symm ▸ ha⟩

private theorem twoPoints {s : Row α} (hs : #s = 2) {a : α} (ha : a ∈ s) :
    ∃ b, a ≠ b ∧ s = {a,b} := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hs
  rcases mem_insert.mp ha with h | h
  · subst x
    exact ⟨y,hxy,rfl⟩
  have := mem_singleton.mp h
  subst y
  exact ⟨x,hxy.symm,pair_comm _ _⟩

/-- A touching private row must contain the tip of the other row. -/
theorem contactTip (sp : #p = k) (up : Touch k u p) (pq : Touch k p q)
    (uq : Avoid k u q) (added : e ∈ p \ u) : e ∈ q := by
  by_contra ng
  have hs : p ∩ q ⊆ u ∩ q := by
    intro z hz
    obtain ⟨zp,zq⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨?_,zq⟩
    by_contra zu
    have := card_le_one.mp (diffSmall sp (rev up)) z (mem_sdiff.mpr ⟨zp,zu⟩) e added
    exact ng (this ▸ zq)
  have := card_le_card hs
  unfold Touch at pq
  unfold Avoid at uq
  omega

private theorem keep (su : #u = k) (up : Touch k u p)
    (hd : d ∈ u \ p) (hv : h ∈ u) (ne : h ≠ d) : h ∈ p := by
  by_contra hn
  exact ne (card_le_one.mp (diffSmall su up) h (mem_sdiff.mpr ⟨hv,hn⟩) d hd)

/-- One arm at the central representative u, in coordinates relative to u. -/
structure StarArm (u v q : Row α) (d e f h c : α) : Prop where
  inside : h ∈ u
  outside : c ∉ u
  fh : f ≠ h
  dh : d ≠ h
  ec : e ≠ c
  delV : u \ v = {f,h}
  addV : v \ u = {e,c}
  delQ : u \ q = {d,h}
  addQ : q \ u = {e,c}

theorem armForm (su : #u = k) (sv : #v = k) (sp : #p = k) (sq : #q = k)
    (uv : #(u ∩ v) + 2 = k) (up : Touch k u p) (vq : Touch k v q)
    (pq : Touch k p q) (uq : Avoid k u q) (pv : Avoid k p v)
    (hd : d ∈ u \ p) (he : e ∈ p \ u) (hf : f ∈ q \ v) (ef : e ≠ f) :
    f ∈ u ∩ p ∧ d ∈ v ∧ ∃ h c, StarArm u v q d e f h c := by
  have eq := contactTip sp up pq uq he
  have fp := contactTip sq vq (rev pq) (flip pv) hf
  have fu := keep sp (rev up) he fp ef.symm
  have ev := keep sq (rev vq) hf eq ef
  obtain ⟨du,dp⟩ := mem_sdiff.mp hd
  obtain ⟨ep,eu⟩ := mem_sdiff.mp he
  obtain ⟨fq,fv⟩ := mem_sdiff.mp hf
  have dq : d ∉ q := fun hq => dp ((common sp up (rev pq) uq).2 (mem_inter.mpr ⟨du,hq⟩))
  have dv : d ∈ v := by
    by_contra dn
    have hs : u ∩ v ⊂ p ∩ v := by
      constructor
      · intro z hz
        obtain ⟨zu,zv⟩ := mem_inter.mp hz
        exact mem_inter.mpr ⟨keep su up hd zu (fun h => dn (h ▸ zv)),zv⟩
      exact fun h => eu (mem_inter.mp (h (mem_inter.mpr ⟨ep,ev⟩))).1
    have := card_lt_card hs
    unfold Avoid at pv
    omega
  have cu := card_sdiff_add_card_inter u v
  have cv := card_sdiff_add_card_inter v u
  rw [inter_comm v u] at cv
  obtain ⟨h,fh,delV⟩ := twoPoints (show #(u \ v) = 2 by omega) (mem_sdiff.mpr ⟨fu,fv⟩)
  obtain ⟨c,ec,addV⟩ := twoPoints (show #(v \ u) = 2 by omega) (mem_sdiff.mpr ⟨ev,eu⟩)
  have hmem : h ∈ u \ v := by rw [delV]; simp
  have cmem : c ∈ v \ u := by rw [addV]; simp
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hmem
  obtain ⟨_,cu'⟩ := mem_sdiff.mp cmem
  have dh : d ≠ h := fun h => hv (h ▸ dv)
  have vq' := uniquePoint sv vq (mem_sdiff.mpr ⟨dv,dq⟩)
  have qv' := uniquePoint sq (rev vq) hf
  refine ⟨mem_inter.mpr ⟨fu,fp⟩,dv,h,c,hu,cu',fh,dh,ec,delV,addV,?_,?_⟩
  · ext z
    have a := show z ∈ u \ v ↔ z ∈ ({f,h} : Row α) from delV ▸ Iff.rfl
    have b := show z ∈ v \ q ↔ z ∈ ({d} : Row α) from vq' ▸ Iff.rfl
    have g := show z ∈ q \ v ↔ z ∈ ({f} : Row α) from qv' ▸ Iff.rfl
    simp only [mem_sdiff,mem_insert,mem_singleton] at *
    grind
  ext z
  have a := show z ∈ v \ u ↔ z ∈ ({e,c} : Row α) from addV ▸ Iff.rfl
  have b := show z ∈ v \ q ↔ z ∈ ({d} : Row α) from vq' ▸ Iff.rfl
  have g := show z ∈ q \ v ↔ z ∈ ({f} : Row α) from qv' ▸ Iff.rfl
  simp only [mem_sdiff,mem_insert,mem_singleton] at *
  grind

/-- The missing points and outside points at the two arms are distinct. -/
theorem armSeparation (sv : #v = k) (vw : Avoid k v w)
    (left : StarArm u v q d e f h c) (right : StarArm u w r d e f i b) :
    h ≠ i ∧ c ≠ b := by
  have hv := card_sdiff_add_card_inter v w
  unfold Avoid at vw
  have big : 2 ≤ #(v \ w) := by omega
  have sub : v \ w ⊆ ({i,c} : Row α) := by
    intro z hz
    have a : z ∈ u \ v ↔ z ∈ ({f,h} : Row α) := by rw [left.delV]
    have g : z ∈ v \ u ↔ z ∈ ({e,c} : Row α) := by rw [left.addV]
    have j : z ∈ u \ w ↔ z ∈ ({f,i} : Row α) := by rw [right.delV]
    have l : z ∈ w \ u ↔ z ∈ ({e,b} : Row α) := by rw [right.addV]
    simp only [mem_sdiff,mem_insert,mem_singleton] at *
    grind
  have eq := eq_of_subset_of_card_le sub (by
    have hh := card_insert_le i ({c} : Row α)
    rw [card_singleton] at hh
    omega)
  have im : i ∈ v \ w := by rw [eq];simp
  have cm : c ∈ v \ w := by rw [eq];simp
  have hn : h ∉ v := (mem_sdiff.mp (show h ∈ u \ v by rw [left.delV];simp)).2
  have bw : b ∈ w := (mem_sdiff.mp (show b ∈ w \ u by rw [right.addV];simp)).1
  constructor
  · exact fun he => hn (he.symm ▸ (mem_sdiff.mp im).1)
  exact fun he => (mem_sdiff.mp cm).2 (he.symm ▸ bw)

end PrivateCover
