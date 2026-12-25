module

public import PositionArcs

/-! A directed path on three distinct vertices suffices among four rows. The last row avoids the third row, which avoids the second. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

theorem choose_away (d : #t = 4) (m : Avoid t u) : ∃ E ⊆ t, #E = 2 ∧ Disjoint E u := by
  have a := card_sdiff_add_card_inter t u
  unfold Avoid at m
  obtain ⟨E,s,w⟩ := exists_subset_card_eq (by omega : 2 ≤ #(t \ u))
  exact ⟨E,(subset_sdiff.mp s).1,w,(subset_sdiff.mp s).2⟩

theorem fourth_row (b : #A = 4) (a : t ∈ A) (d : u ∈ A) (e : v ∈ A)
    (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v) :
    ∃ w ∈ A, w ≠ t ∧ w ≠ u ∧ w ≠ v ∧ A = {t,u,v,w} := by
  have z : ({t,u,v} : Family α) ⊆ A :=
    insert_subset a (insert_subset d (singleton_subset_iff.mpr e))
  have g : #(A \ {t,u,v}) = 1 := by
    rw [card_sdiff_of_subset z,card_triple_eq_three_iff.mpr ⟨tu,tv,uv⟩,b]
  obtain ⟨w,q⟩ := card_eq_one.mp g
  obtain ⟨m,l⟩ := mem_sdiff.mp (show w ∈ A \ {t,u,v} by rw [q];simp)
  simp only [mem_insert,mem_singleton,not_or] at l
  have p := union_sdiff_of_subset z
  rw [q] at p
  exact ⟨w,m,l.1,l.2.1,l.2.2,by simpa only [insert_union,singleton_union] using p.symm⟩

theorem arc_path (o : Uniform A) (b : #A = 4) (a : t ∈ A) (d : u ∈ A) (e : v ∈ A)
    (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (first : Arc A t u) (second : Arc A u v) : Good A := by
  obtain ⟨w,k,wt,wu,wv,c⟩ := fourth_row b a d e tu tv uv
  obtain ⟨R,s₁,p₁,q₁⟩ := first
  obtain ⟨S,s₂,p₂,q₂⟩ := second
  obtain ⟨T,s₃,p₃,l₃⟩ := choose_away (o.size _ e) (o.apart _ e _ d uv.symm)
  obtain ⟨W,s₄,p₄,l₄⟩ := choose_away (o.size _ k) (o.apart _ k _ e wv)
  have l₁ := q₁ _ e tv.symm uv.symm
  have l₂ := q₁ _ k wt wu
  have l₅ := q₂ _ k wu wv
  have l₆ := q₂ _ a tu tv
  let f := fun y : Row α => if y = t then R else if y = u then S else if y = v then T else W
  apply Good.of_parts (mark := f)
  · intro y j
    rw [c,mem_insert,mem_insert,mem_insert,mem_singleton] at j
    unfold f
    grind only
  · intro y j
    rw [c,mem_insert,mem_insert,mem_insert,mem_singleton] at j
    unfold f
    grind only
  intro y j z h n
  simp only [c,mem_insert,mem_singleton] at j h
  unfold f
  grind only

end Representatives.Positions
