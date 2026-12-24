module

public import StarGeometry
import all PrivateDirections

@[expose] public section

/-!
# Forced extensions in a star

Compare an arbitrary row t with the old centre u. Its incidences
with four points of u and three points outside u determine how
each of the eight intersection sizes differs from #(u ∩ t).
-/

namespace PrivateCover
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
variable {u v w p q r x y t : Row α} {d e f h i b c : α}

private def bit (t : Row α) (a : α) : ℕ := if a ∈ t then 1 else 0

private theorem bit_le (t : Row α) (a : α) : bit t a ≤ 1 := by
  unfold bit
  split <;> decide

private theorem hit_insert {s : Row α} {a : α} (ha : a ∉ s) (t : Row α) :
    #(insert a s ∩ t) = #(s ∩ t) + bit t a := by
  by_cases h : a ∈ t
  · rw [insert_inter_of_mem h,card_insert_of_notMem]
    · simp [bit,h]
    exact fun hp => ha (mem_inter.mp hp).1
  simp [insert_inter_of_notMem h,bit,h]

private theorem hit_one (a : α) (t : Row α) :
    #(({a} : Row α) ∩ t) = bit t a := by
  simpa using hit_insert (notMem_empty a) t

private theorem hit_pair {a b : α} (hab : a ≠ b) (t : Row α) :
    #(({a,b} : Row α) ∩ t) = bit t b + bit t a := by
  rw [hit_insert (by simpa using hab),hit_one]

private theorem compare_hits (u v t : Row α) :
    #(u ∩ t) + #((v \ u) ∩ t) = #(v ∩ t) + #((u \ v) ∩ t) := by
  have a := card_sdiff_add_card_inter (u ∩ t) (v ∩ t)
  have b := card_sdiff_add_card_inter (v ∩ t) (u ∩ t)
  rw [inter_comm (v ∩ t) (u ∩ t)] at b
  rw [show (u ∩ t) \ (v ∩ t) = (u \ v) ∩ t by ext; simp; tauto] at a
  rw [show (v ∩ t) \ (u ∩ t) = (v \ u) ∩ t by ext; simp; tauto] at b
  omega

private theorem inside_budget (su : #u = k) (t : Row α)
    (du : d ∈ u) (fu : f ∈ u) (hu : h ∈ u) (iu : i ∈ u)
    (df : d ≠ f) (dh : d ≠ h) (di : d ≠ i) (fh : f ≠ h) (fi : f ≠ i) (hi : h ≠ i) :
    #(u ∩ t) + 4 ≤ k + bit t d + bit t f + bit t h + bit t i := by
  let s : Row α := {d,f,h,i}
  have sub : s ⊆ u := by
    intro z hz
    simp only [s,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : #s = 4 := by simp [s,df,dh,di,fh,fi,hi]
  have hits : #(s ∩ t) = bit t i + bit t h + bit t f + bit t d := by
    unfold s
    rw [hit_insert (by simp [df,dh,di]),hit_insert (by simp [fh,fi]),hit_pair hi]
  have hs : s \ t ⊆ u \ t := by
    intro z hz
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  have := card_le_card hs
  have a := card_sdiff_add_card_inter s t
  have b := card_sdiff_add_card_inter u t
  omega

private theorem outside_budget (st : #t = k) (eu : e ∉ u) (cu : c ∉ u) (bu : b ∉ u)
    (ec : e ≠ c) (eb : e ≠ b) (cb : c ≠ b) :
    #(u ∩ t) + bit t e + bit t c + bit t b ≤ k := by
  let s : Row α := {e,c,b}
  have hits : #(s ∩ t) = bit t b + bit t c + bit t e := by
    unfold s
    rw [hit_insert (by simp [ec,eb]),hit_pair cb]
  have hs : s ∩ t ⊆ t \ u := by
    intro z hz
    obtain ⟨zs,zt⟩ := mem_inter.mp hz
    refine mem_sdiff.mpr ⟨zt,?_⟩
    simp only [s,mem_insert,mem_singleton] at zs
    rcases zs with rfl | rfl | rfl <;> assumption
  have := card_le_card hs
  have a := card_sdiff_add_card_inter t u
  rw [inter_comm t u] at a
  omega

/-- The extension statements needed for the two sequences of swaps. -/
structure ForcedRows (k : ℕ) (u v w p q r x y : Row α) : Prop where
  separated : Avoid k q r
  first : ∀ t : Row α, #t = k → Touch k u t → Touch k v t → Avoid k w t → Avoid k q t →
    t = x ∧ Avoid k p t
  second : ∀ t : Row α, #t = k → Touch k w t → Avoid k p t → Avoid k x t →
    (Touch k u t ∨ Touch k v t) → (Touch k u t ∨ Touch k q t ∨ Touch k r t) →
    t = y ∧ Touch k u t ∧ Avoid k v t ∧ Touch k r t
  last : ∀ t : Row α, #t = k → Touch k p t → Avoid k v t → Avoid k y t →
    Touch k u t → Touch k w t → False

private def Scores (k : ℕ) (u v w p q r x y t : Row α) : Prop :=
  ∃ D F H I E C B : ℕ,
    D ≤ 1 ∧ F ≤ 1 ∧ H ≤ 1 ∧ I ≤ 1 ∧ E ≤ 1 ∧ C ≤ 1 ∧ B ≤ 1 ∧
    #(u ∩ t) + 4 ≤ k + D + F + H + I ∧ #(u ∩ t) + E + C + B ≤ k ∧
    #(u ∩ t) + E = #(p ∩ t) + D ∧
    #(u ∩ t) + (C + E) = #(v ∩ t) + (H + F) ∧
    #(u ∩ t) + (C + E) = #(q ∩ t) + (H + D) ∧
    #(u ∩ t) + (B + E) = #(w ∩ t) + (I + F) ∧
    #(u ∩ t) + (B + E) = #(r ∩ t) + (I + D) ∧
    #(u ∩ t) + C = #(x ∩ t) + F ∧ #(u ∩ t) + B = #(y ∩ t) + I

private theorem separate (sq : #q = k) (left : StarArm u v q d e f h c)
    (right : StarArm u w r d e f i b) (hi : h ≠ i) (cb : c ≠ b) : Avoid k q r := by
  have iq : i ∈ q := by
    by_contra hn
    have hh := mem_sdiff.mpr ⟨right.inside,hn⟩
    rw [left.delQ] at hh
    simp [right.dh.symm,hi.symm] at hh
  have ir : i ∉ r := (mem_sdiff.mp (show i ∈ u \ r by rw [right.delQ];simp)).2
  have cq : c ∈ q := (mem_sdiff.mp (show c ∈ q \ u by rw [left.addQ];simp)).1
  have cr : c ∉ r := by
    intro hh
    have a := mem_sdiff.mpr ⟨hh,left.outside⟩
    rw [right.addQ] at a
    simp [left.ec.symm,cb] at a
  have ic : i ≠ c := fun he => left.outside (he ▸ right.inside)
  have sub : ({i,c} : Row α) ⊆ q \ r := by
    intro z hz
    rcases mem_insert.mp hz with he|hs
    · exact he.symm ▸ mem_sdiff.mpr ⟨iq,ir⟩
    exact (mem_singleton.mp hs).symm ▸ mem_sdiff.mpr ⟨cq,cr⟩
  have := card_le_card sub
  simp [ic] at this
  have a := card_sdiff_add_card_inter q r
  unfold Avoid
  omega

private theorem equal_from_hits (sx : #x = k) (st : #t = k) (h : k ≤ #(x ∩ t)) :
    t = x := by
  have a := eq_of_subset_of_card_le inter_subset_left (s := x ∩ t) (by omega)
  have b := eq_of_subset_of_card_le inter_subset_right (s := x ∩ t) (by omega)
  exact b.symm.trans a

private theorem force (qr : Avoid k q r) (sx : #x = k) (sy : #y = k)
    (scores : ∀ t, #t = k → Scores k u v w p q r x y t) :
    ForcedRows k u v w p q r x y := by
  refine ⟨qr,?_,?_,?_⟩
  · intro t st ut vt wt qt
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := scores t st
    unfold Touch at ut vt
    unfold Avoid at wt qt
    refine ⟨equal_from_hits sx st ?_,?_⟩
    · omega
    unfold Avoid
    omega
  · intro t st wt pt xt one two
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := scores t st
    unfold Touch at wt one two
    unfold Avoid at pt xt
    refine ⟨equal_from_hits sy st ?_,?_,?_,?_⟩
    · omega
    · unfold Touch; omega
    · unfold Avoid; omega
    unfold Touch
    omega
  intro t st pt vt yt ut wt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := scores t st
  unfold Touch at pt ut wt
  unfold Avoid at vt yt
  omega

private theorem swapShape (su : #u = k) {a z : α} (ha : a ∈ u) (hz : z ∉ u) :
    #(insert z (u.erase a)) = k ∧ u \ insert z (u.erase a) = {a} ∧
    insert z (u.erase a) \ u = {z} := by
  have ne : a ≠ z := fun h => hz (h ▸ ha)
  have he := card_erase_add_one ha
  refine ⟨?_,?_,?_⟩
  · rw [card_insert_of_notMem (by simp [hz]),he,su]
  · ext t
    simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton]
    grind
  ext t
  simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton]
  grind

/-- All conclusions refer to genuine rows of the ambient rank. -/
theorem starCounts (su : #u = k) (sp : #p = k) (sq : #q = k)
    (up : Touch k u p) (hd : d ∈ u \ p) (he : e ∈ p \ u) (hf : f ∈ u ∩ p)
    (left : StarArm u v q d e f h c) (right : StarArm u w r d e f i b)
    (hi : h ≠ i) (cb : c ≠ b) : ∃ x y, ForcedRows k u v w p q r x y := by
  obtain ⟨du,dp⟩ := mem_sdiff.mp hd
  obtain ⟨fu,fp⟩ := mem_inter.mp hf
  have df : d ≠ f := fun heq => dp (heq.symm ▸ fp)
  have eu := (mem_sdiff.mp he).2
  have delP : u \ p = {d} := by
    ext z
    constructor
    · exact fun hz => mem_singleton.mpr (card_le_one.mp (diffSmall su up) z hz d hd)
    exact fun hz => (mem_singleton.mp hz).symm ▸ hd
  have addP : p \ u = {e} := by
    ext z
    constructor
    · exact fun hz => mem_singleton.mpr (card_le_one.mp (diffSmall sp (rev up)) z hz e he)
    exact fun hz => (mem_singleton.mp hz).symm ▸ he
  let x := insert c (u.erase f)
  let y := insert b (u.erase i)
  obtain ⟨sx,delX,addX⟩ := swapShape su fu left.outside
  obtain ⟨sy,delY,addY⟩ := swapShape su right.inside right.outside
  refine ⟨x,y,force (separate sq left right hi cb) sx sy ?_⟩
  intro t st
  refine ⟨bit t d,bit t f,bit t h,bit t i,bit t e,bit t c,bit t b,
    bit_le _ _,bit_le _ _,bit_le _ _,bit_le _ _,bit_le _ _,bit_le _ _,bit_le _ _,
    inside_budget su t du fu left.inside right.inside df left.dh right.dh left.fh right.fh hi,
    outside_budget st eu left.outside right.outside left.ec right.ec cb,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [addP,delP,hit_one] using compare_hits u p t
  · simpa only [left.addV,left.delV,hit_pair left.ec,hit_pair left.fh] using compare_hits u v t
  · simpa only [left.addQ,left.delQ,hit_pair left.ec,hit_pair left.dh] using compare_hits u q t
  · simpa only [right.addV,right.delV,hit_pair right.ec,hit_pair right.fh] using compare_hits u w t
  · simpa only [right.addQ,right.delQ,hit_pair right.ec,hit_pair right.dh] using compare_hits u r t
  · simpa only [x,addX,delX,hit_one] using compare_hits u x t
  simpa only [y,addY,delY,hit_one] using compare_hits u y t

end PrivateCover
