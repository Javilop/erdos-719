module

public import WidePayment
import all PrivateDirections

/-! Omissions and additions relative to a target. The rank cancels in every distance comparison. -/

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

structure Shape (t u H R : Row α) : Prop where
  holes : t \ u = H
  outer : u \ t = R

theorem Move.shape (x : Move t u a b) : Shape t u {a} {b} := ⟨x.1,x.2⟩

theorem Pivot.shape (x : Pivot t u p a b d e) : Shape t p {a,d} {b,e} := by
  constructor
  · ext i
    simp only [mem_sdiff,mem_insert,mem_singleton]
    by_cases g : i ∈ t
    · rw [x.core g]
      grind only
    have d := x.within
    have l := x.stem.lost.1
    grind only
  ext i
  simp only [mem_sdiff,mem_insert,mem_singleton]
  by_cases g : i ∉ t
  · rw [x.outside g]
    exact and_iff_left g
  have d := x.beyond
  have l := x.stem.fresh.2
  grind only

namespace Shape
variable {H' R' : Row α}

theorem mem_holes (g : Shape t u H R) : a ∈ H ↔ a ∈ t ∧ a ∉ u := by rw [←g.holes,mem_sdiff]
theorem mem_outer (g : Shape t u H R) : a ∈ R ↔ a ∈ u ∧ a ∉ t := by rw [←g.outer,mem_sdiff]

theorem extend (g : Shape t u H R) (m : Move u v d e) (l : d ∈ t) (f : e ∉ t) :
    Shape t v (insert d H) (insert e R) := by
  have x := m.lost.1
  constructor <;> ext i <;>
    simp only [mem_insert,g.mem_holes,g.mem_outer,mem_sdiff,m.mem] <;> grind only

theorem move_outer (g : Shape t u H R) (m : Move u v d e) (l : d ∉ t) (f : e ∉ t) :
    Shape t v H (insert e (R.erase d)) := by
  constructor <;> ext i <;>
    simp only [mem_insert,mem_erase,g.mem_holes,g.mem_outer,mem_sdiff,m.mem] <;> grind only

theorem distance (g : Shape t u H R) (h : Shape t v H' R') :
    #(u ∩ v) + #(H ∪ H') = #t + #(R ∩ R') := by
  have a : H ∪ H' = t \ (u ∩ v) := by
    ext i
    simp only [mem_union,g.mem_holes,h.mem_holes,mem_sdiff,mem_inter]
    grind only
  have b : R ∩ R' = (u ∩ v) \ t := by
    ext i
    simp only [mem_inter,g.mem_outer,h.mem_outer,mem_sdiff]
    grind only
  have j := card_sdiff_add_card_inter t (u ∩ v)
  have l := card_sdiff_add_card_inter (u ∩ v) t
  rw [inter_comm (u ∩ v) t] at l
  rw [a,b]
  omega

theorem avoid_iff (g : Shape t u H R) (h : Shape t v H' R') (s : #t = k) :
    Avoid k u v ↔ #(R ∩ R') + 2 ≤ #(H ∪ H') := by
  have c := g.distance h
  unfold Avoid
  omega

theorem far (g : Shape t u H R) (h : Shape t v H' R') (s : #t = k)
    (b : #R + 2 ≤ #(H ∪ H')) : Avoid k u v :=
  (g.avoid_iff h s).mpr (le_trans (Nat.add_le_add_right (card_le_card inter_subset_left) _) b)

theorem separate (g : Shape t u H R) (h : Shape t v H' R') (s : #t = k)
    (i : a ∈ R) (j : a ∉ R') (b : #R + 1 ≤ #(H ∪ H')) : Avoid k u v := by
  apply (g.avoid_iff h s).mpr
  have e : R ∩ R' ⊆ R.erase a := fun _ e =>
    mem_erase.mpr ⟨fun z => j (z ▸ (mem_inter.mp e).2),(mem_inter.mp e).1⟩
  have x := card_le_card e
  have y := card_erase_add_one i
  omega

theorem outside_target (g : Shape t u H R) (s : #t = k) (b : 2 ≤ #H) : Avoid k u t := by
  have h := card_sdiff_add_card_inter t u
  rw [g.holes] at h
  apply flip
  unfold Avoid
  omega

theorem inside_target (g : Shape t u H R) (s : #t = k) (b : #H = 1) : Touch k u t :=
  rev (touch_of_small s (by rw [g.holes,b]))

end Shape

theorem pair_size (e : a ≠ b) : #({a,b} : Row α) = 2 := by simp [e]

theorem three_size (e : a ≠ b) (f : a ≠ c) (g : b ≠ c) : #({a,b,c} : Row α) = 3 :=
  by simp [e,f,g]

theorem union_plus {n : ℕ} (a : #H = n) (i : d ∈ R) (g : d ∉ H) : n + 1 ≤ #(H ∪ R) := by
  have m : insert d H ⊆ H ∪ R := insert_subset (mem_union_right _ i) subset_union_left
  exact le_trans (by rw [card_insert_of_notMem g,a]) (card_le_card m)

theorem union_two {n : ℕ} (a : #H = n) (i : d ∈ R) (j : e ∈ R) (g : d ∉ H)
    (p : e ∉ H) (b : d ≠ e) : n + 2 ≤ #(H ∪ R) := by
  have m : insert d (insert e H) ⊆ H ∪ R :=
    insert_subset (mem_union_right _ i) (insert_subset (mem_union_right _ j) subset_union_left)
  exact le_trans (by rw [card_insert_of_notMem (by simp [g,b]),card_insert_of_notMem p,a])
    (card_le_card m)

theorem three_unique {n : ℕ} (a : #H = n) (b : #R = n)
    (i : #(H ∪ R) ≤ n) : H = R := by
  have g : H = H ∪ R := eq_of_subset_of_card_le subset_union_left (by omega)
  exact g.trans (eq_of_subset_of_card_le subset_union_right (by omega)).symm

end PrivateCover.Full
