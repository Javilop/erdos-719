module

public import ManyPairs
import all PrivateDirections

/-! Rank three. Pointwise forms of the distance and incidence tests. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Three
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


def tri (a b c : α) : Row α := {a,b,c}

theorem mem_tri : i ∈ tri a b c ↔ i = a ∨ i = b ∨ i = c := by simp [tri]

theorem swap (a b c : α) : tri a b c = tri b a c := insert_comm _ _ _

theorem rot (a b c : α) : tri a b c = tri c a b := by
  ext
  simp only [mem_tri]
  grind only

theorem distinct (s : #(tri a b c) = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have p := card_insert_le a ({b,c} : Row α)
  unfold tri at s
  constructor
  · intro e;rw [e,insert_eq_of_mem (mem_insert_self _ _)] at s
    have := card_insert_le b ({c} : Row α)
    rw [card_singleton] at this
    omega
  constructor
  · intro e;rw [e,insert_eq_of_mem (by simp : c ∈ ({b,c} : Row α))] at s
    have := card_insert_le b ({c} : Row α)
    rw [card_singleton] at this
    omega
  intro e
  rw [e,insert_eq_of_mem (mem_singleton_self _),card_singleton] at p
  rw [e,insert_eq_of_mem (mem_singleton_self _)] at s
  omega

theorem short (s : #u = 2) (ha : a ∈ u) (hb : b ∈ u) (e : a ≠ b) : u = {a,b} :=
  (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    (s.le.trans (pair_size e).ge)).symm

theorem unique (s : #u = 2) (ha : a ∈ u) (hb : b ∈ u) (hc : c ∈ u)
    (e : a ≠ b) (f : a ≠ c) : b = c := by
  rw [short s ha hb e,mem_insert,mem_singleton] at hc
  exact (hc.resolve_left (Ne.symm f)).symm

theorem touch (n : a ≠ b) (ha : a ∈ u) (hb : b ∈ u) (va : a ∈ v) (vb : b ∈ v) :
    Touch 3 u v := by
  have s : ({a,b} : Row α) ⊆ u ∩ v :=
    insert_subset (mem_inter.mpr ⟨ha,va⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb,vb⟩))
  have g := card_le_card s
  rw [pair_size n] at g
  unfold Touch
  omega

theorem same (g : Avoid 3 u v) (ha : a ∈ u) (hb : b ∈ u) (va : a ∈ v) (vb : b ∈ v) :
    a = b := by_contra fun ng => disjoint_tests (touch ng ha hb va vb) g

theorem avoid : Avoid 3 u v ↔ ∀ a ∈ u, ∀ b ∈ u, a ∈ v → b ∈ v → a = b := by
  refine ⟨fun g _ i _ j => same g i j,fun g => ?_⟩
  have c : #(u ∩ v) ≤ 1 := card_le_one.mpr (by
    intro i hi j hj
    exact g _ (mem_inter.mp hi).1 _ (mem_inter.mp hj).1 (mem_inter.mp hi).2 (mem_inter.mp hj).2)
  unfold Avoid
  omega

theorem can_avoid (x : a ∉ u ∧ b ∉ u ∨ a ∉ u ∧ c ∉ u ∨ b ∉ u ∧ c ∉ u) :
    Avoid 3 (tri a b c) u := by
  rw [avoid]
  simp only [mem_tri]
  grind only

theorem one (x : Touch 3 (tri a b c) u) :
    a ∈ u ∧ b ∈ u ∨ a ∈ u ∧ c ∈ u ∨ b ∈ u ∧ c ∈ u := by
  by_contra ng
  exact disjoint_tests x (can_avoid (by grind only))

theorem shared (g : Avoid 3 (tri a b c) u) (s : #(tri a b c) = 3) :
    ¬(a ∈ u ∧ b ∈ u) ∧ ¬(a ∈ u ∧ c ∈ u) ∧ ¬(b ∈ u ∧ c ∈ u) := by
  obtain ⟨e,f,h⟩ := distinct s
  exact ⟨fun p => e (same g (by simp [tri]) (by simp [tri]) p.1 p.2),
    fun p => f (same g (by simp [tri]) (by simp [tri]) p.1 p.2),
    fun p => h (same g (by simp [tri]) (by simp [tri]) p.1 p.2)⟩

theorem plus (h : Frame 3 F M) (a' : u ∈ M) (b' : v ∈ M)
    (n : a ≠ b) (ha : a ∈ u) (hb : b ∈ u) (va : a ∈ v) (vb : b ∈ v) : u = v :=
  by_contra fun ng => disjoint_tests (touch n ha hb va vb) (h.pk _ a' _ b' ng)

theorem erase_left (e : a ≠ b) (f : a ≠ c) : (tri a b c).erase a = {b,c} := by
  ext
  simp only [mem_erase,mem_tri,mem_insert,mem_singleton]
  grind only

theorem replace_left (e : a ≠ b) (f : a ≠ c) (d : α) :
    replaceRow (tri a b c) a d = tri d b c := by rw [replaceRow,erase_left e f];rfl

theorem shift (e : a ≠ b) (f : a ≠ c) (m : Move (tri a b c) u a d) : u = tri d b c :=
  m.build.trans (replace_left e f d)

theorem pick_out (s : #u = 3) (ha : a ∈ u) (hb : b ∈ u) (e : a ≠ b) :
    ∃ c, u = tri a b c := by
  have r : #((u.erase a).erase b) = 1 := by
    have r := card_erase_add_one ha
    have p := card_erase_add_one (mem_erase.mpr ⟨e.symm,hb⟩)
    omega
  obtain ⟨c,x⟩ := card_eq_one.mp r
  exact ⟨c,by rw [tri,←x,insert_erase (mem_erase.mpr ⟨e.symm,hb⟩),insert_erase ha]⟩

theorem rep (s : #u = 3) (h : u = tri a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  distinct (h ▸ s)

end PrivateCover.Full.Three
