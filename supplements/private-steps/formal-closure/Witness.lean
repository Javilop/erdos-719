module

public import Matching
import all PrivateDirections

/-! The exact obstruction to using the first forced row against an unpaired option. -/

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

variable [Nonempty α]

variable {Y : Scene k F M}

variable {P C : Row α → Row α}

namespace Shape
variable {H' R' : Row α}

omit [Nonempty α] in
theorem close_count (x : Shape t u H R) (y : Shape t v H' R') (s : #t = k)
    (e : Touch k u v) : #(H ∪ H') ≤ #R + 1 := by
  by_contra ng
  exact disjoint_tests e (x.far y s (by omega))

omit [Nonempty α] in
theorem close_sub (x : Shape t u H R) (y : Shape t v H' R') (s : #t = k)
    (e : Touch k u v) (c : #R + 1 ≤ #(H ∪ H')) : R ⊆ R' :=
  fun _ i => by_contra fun ng => disjoint_tests e (x.separate y s i ng c)

omit [Nonempty α] in
theorem one_off (x : Shape t u H R) (y : Shape t v H' R') (s : #t = k)
    (c : #H' ≤ #R + 1) (b : H ⊆ H') (g : R ⊆ R') : Touch k u v := by
  by_contra ng
  have n := (x.avoid_iff y s).mp (not_touch.mp ng)
  rw [union_eq_right.mpr b,inter_eq_left.mpr g] at n
  omega

end Shape

namespace Aux
variable (g' : Aux Y t P)

def Witness (g : Aux Y t P) (u : Row α) :=
  u ∈ lonely Y t P ∧ gone u t = g.last ∧ gone u (P u) = g.pair.aR ∧
  gone (P u) u = g.pair.bL ∧ gone t u ≠ g.dir

def Open (g : Aux Y t P) := ¬ ∃ u, g.Witness u

theorem unpaired_ne (h : u ∈ lonely Y t P) : u ≠ g'.row :=
  fun e => g'.outside (e ▸ (mem_sdiff.mp h).1)

theorem unpaired_priv (h : u ∈ lonely Y t P) : Avoid k (P u) g'.row :=
  (g'.pair.pending.picks _ (lonely_own h)).1.2.2.2 _ g'.neighbour.1.v_mem (g'.unpaired_ne h).symm

theorem witness (h : u ∈ lonely Y t P) (e : Touch k g'.rowD (P u)) : g'.Witness u := by
  have x := g'.pair.pending.solo h
  have y := g'.pair.other_hole h
  have i := union_plus g'.pair.hole_size
    (mem_insert_self (gone t u) ({gone u (P u)} : Row α)) y
  have b := g'.shapeD.close_sub x.shape g'.pair.size e (by rw [g'.b_size];exact i)
  have no := g'.pair.other_pin h
  have t' : gone (P u) u = g'.pair.bL := by
    have d := b (mem_insert_of_mem (mem_singleton_self g'.pair.bL))
    rcases mem_insert.mp d with w | w
    · exact False.elim (no (w ▸ g'.pair.bL_mem))
    exact (mem_singleton.mp w).symm
  have a : gone u t = g'.last := by
    rcases mem_insert.mp (b (mem_insert_self _ _)) with w | w
    · exact w.symm
    exact False.elim (g'.last_left ((mem_singleton.mp w).trans t'))
  have d : gone u (P u) ∈ g'.pair.holes := by
    by_contra ng
    have j := union_two g'.pair.hole_size
      (mem_insert_self (gone t u) ({gone u (P u)} : Row α))
      (mem_insert_of_mem (mem_singleton_self _)) y ng x.ad
    have s := g'.shapeD.close_count x.shape g'.pair.size e
    rw [g'.b_size] at s
    omega
  have l : gone u (P u) = g'.pair.aR := by
    rcases mem_insert.mp d with w | w
    · have n : u ≠ g'.pair.left := fun f => g'.pair.unpaired h (f.symm ▸
        (show g'.pair.left ∈ g'.pair.edge from mem_insert_self _ _))
      exact False.elim (x.exclude (Y.frame.rep_size g'.pair.oi.1) g'.pair.one
        ((g'.pair.pending.picks _ (lonely_own h)).1.2.2.2 _ g'.pair.oi.1 n.symm) w t')
    exact mem_singleton.mp w
  refine ⟨h,a,l,t',?_⟩
  intro g
  apply disjoint_tests _ (g'.unpaired_priv h)
  apply x.shape.one_off g'.shapeU g'.pair.size
  · rw [g'.count,pair_size x.be]
  · rw [g,l]
    exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem g'.pair.aR_mem))
  rw [a,t']
  exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr
    (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))

theorem no_d (x : g'.Open) (h : u ∈ lonely Y t P) : Avoid k (P u) g'.rowD :=
  flip (not_touch.mp fun e => x ⟨_,g'.witness h e⟩)

end Aux

end PrivateCover.Full
