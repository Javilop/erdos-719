module

public import Frame
import all PrivateDirections

/-! One-point changes and elementary distance tests. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

def Move (u p : Row α) (d e : α) := u \ p = {d} ∧ p \ u = {e}

theorem Move.reverse (h : Move u p d e) : Move p u e d := ⟨h.2,h.1⟩

theorem Move.lost (h : Move u p d e) : d ∈ u ∧ d ∉ p :=
  mem_sdiff.mp (show d ∈ u \ p by rw [h.1]; exact mem_singleton_self _)

theorem Move.fresh (h : Move u p d e) : e ∈ p ∧ e ∉ u := h.reverse.lost

theorem Move.keep (h : Move u p d e) (a : i ∈ u) (b : i ≠ d) : i ∈ p := by
  by_contra v
  have g : i ∈ u \ p := mem_sdiff.mpr ⟨a,v⟩
  rw [h.1] at g
  exact b (mem_singleton.mp g)

theorem Move.mem (h : Move u p d e) : i ∈ p ↔ i = e ∨ i ∈ u ∧ i ≠ d := by
  constructor
  · intro y
    by_cases v : i = e
    · exact .inl v
    exact .inr ⟨h.reverse.keep y v,fun c => h.lost.2 (c ▸ y)⟩
  · exact fun g => g.elim (fun c => c.symm ▸ h.fresh.1) fun s => h.keep s.1 s.2

theorem Move.build (h : Move u p d e) : p = insert e (u.erase d) := by
  ext i
  simp only [h.mem,mem_insert,mem_erase,and_comm]

theorem Move.same (h : Move u p d e) (j : Move u q d e) : p = q :=
  h.build.trans j.build.symm

theorem Move.of_mem (ha : d ∈ u) (he : e ∉ u)
    (g : ∀ i, i ∈ p ↔ i = e ∨ i ∈ u ∧ i ≠ d) : Move u p d e := by
  constructor <;> ext i <;> simp only [mem_sdiff,g,mem_singleton] <;> grind only

theorem replace_move (ha : d ∈ u) (he : e ∉ u) : Move u (insert e (u.erase d)) d e :=
  .of_mem ha he (by simp only [mem_insert,mem_erase,and_comm,implies_true])

theorem touch_of_small (hs : #u = k) (v : #(u \ p) ≤ 1) : Touch k u p := by
  have := card_sdiff_add_card_inter u p
  unfold Touch
  omega

theorem Move.touch (h : Move u p d e) (a : #u = k) : Touch k u p :=
  touch_of_small a (by simp only [h.1,card_singleton,le_refl])

theorem touch_self (a : #u = k) : Touch k u u :=
  touch_of_small a (by simp)

theorem avoid_of_two (hs : #u = k) (ha : a ∈ u) (hb : b ∈ u)
    (a' : a ∉ v) (b' : b ∉ v) (e : a ≠ b) : Avoid k u v :=
  not_touch.mp fun h => e (card_le_one.mp (diffSmall hs h)
    _ (mem_sdiff.mpr ⟨ha,a'⟩) _ (mem_sdiff.mpr ⟨hb,b'⟩))

theorem touch_only (hs : #u = k) (h : Touch k u v)
    (ha : a ∈ u) (a' : a ∉ v) (hb : b ∈ u) (b' : b ∉ v) : a = b :=
  card_le_one.mp (diffSmall hs h)
    _ (mem_sdiff.mpr ⟨ha,a'⟩) _ (mem_sdiff.mpr ⟨hb,b'⟩)

theorem touch_except (hs : #u = k) (a : α) (h : ∀ i ∈ u, i ≠ a → i ∈ v) : Touch k u v := by
  apply touch_of_small hs
  have : u \ v ⊆ {a} := by
    intro i hi
    obtain ⟨b,c⟩ := mem_sdiff.mp hi
    exact mem_singleton.mpr (by_contra fun e => c (h i b e))
  exact (card_le_card this).trans (by simp)

variable [Nonempty α]

def pick (u : Row α) := if h : u.Nonempty then h.choose else Classical.arbitrary α

def gone (u p : Row α) := pick (u \ p)

omit [DecidableEq α] in
theorem pick_mem (h : u.Nonempty) : pick u ∈ u := by
  simp only [pick,dite_eq_left h,h.choose_spec]

omit [DecidableEq α] in
theorem pick_one (d : α) : pick ({d} : Row α) = d :=
  mem_singleton.mp (pick_mem (singleton_nonempty d))

theorem Move.gone_eq (h : Move u p d e) : gone u p = d := by
  rw [gone,h.1,pick_one]

theorem Move.named (h : Move u p d e) : Move u p (gone u p) (gone p u) := by
  rwa [h.gone_eq,h.reverse.gone_eq]

theorem sdiff_one_of_touch (su : #u = k) (sp : #p = k) (e : u ≠ p) (h : Touch k u p) :
    u \ p = {gone u p} := by
  have d := diffSmall su h
  have np : (u \ p).Nonempty := by
    by_contra q
    have := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp q)
    exact e (eq_of_subset_of_card_le this (by omega))
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (pick_mem np)) (by simp; exact d)
    |>.symm

theorem move_touch (su : #u = k) (sp : #p = k) (e : u ≠ p) (h : Touch k u p) :
    Move u p (gone u p) (gone p u) :=
  ⟨sdiff_one_of_touch su sp e h,sdiff_one_of_touch sp su (Ne.symm e) (rev h)⟩

theorem Frame.moveTarget (h : Frame k F M) (ht : Target F M t) (v : Own k M t u) :
    Move t u (gone t u) (gone u t) :=
  (move_touch (h.rep_size v.1) (h.target_size ht) (own_ne ht v) v.2).reverse

theorem Frame.movePrivate (h : Frame k F M) (hu : u ∈ M) (hp : Private k F M u p) :
    Move u p (gone u p) (gone p u) :=
  move_touch (h.rep_size hu) (h.private_size hp) (private_ne hu hp) hp.2.2.1

end PrivateCover.Full
