module

public import PositionEndpoints

/-! Two outer incidences are blocked. They are at different singles on paths, and they may close at one single on a cycle. -/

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

theorem Interval.nonempty (d : Interval F S P B I) : B.Nonempty :=
  card_pos.mp (by rw [←d.count];omega)

theorem Interval.internal (d : Interval F S P B I) : I ⊆ vertices S B := by
  intro i m
  obtain ⟨t,a,_,_,_,l,_⟩ := d.joins i m
  exact mem_vertices.mpr ⟨t,a,l⟩

theorem Interval.full (d : Interval F S P B I) (o : Product F S P) (m : i ∈ I) :
    #(incident S B i) = 2 := by
  obtain ⟨t,a,u,b,n,k,l,_⟩ := d.joins i m
  have v : {t,u} ⊆ incident S B i := insert_subset (mem_incident.mpr ⟨a,k⟩)
    (singleton_subset_iff.mpr (mem_incident.mpr ⟨b,l⟩))
  exact le_antisymm (incident_bound o d.rows (mem_contacts.mp k).1)
    ((card_pair_eq_two_iff.mpr n).ge.trans (card_le_card v))

theorem Interval.outer (d : Interval F S P B I) (o : Product F S P) :
    (∑ i ∈ vertices S B \ I, #(incident S B i)) = 2 := by
  have a := sum_sdiff d.internal (f := fun i => #(incident S B i))
  rw [incident_count d.rows,sum_const_nat (fun i h => d.full o h),←d.count] at a
  omega

theorem Interval.ends (d : Interval F S P B I) (o : Product F S P) (p : Paths Reciprocal S) :
    #(vertices S B \ I) = 2 ∧ #B + 1 = #(vertices S B) := by
  have c := sum_le_sum (s := vertices S B \ I) (f := fun _ => 1)
    (fun i l => vertex_pos (mem_sdiff.mp l).1)
  rw [sum_const,d.outer o] at c
  change #(vertices S B \ I) * 1 ≤ 2 at c
  have w := path_vertices o p d.rows d.nonempty
  have k := card_sdiff_add_card_eq_card d.internal
  have g := d.count
  omega

theorem Interval.outer_unique (d : Interval F S P B I) (o : Product F S P)
    (p : Paths Reciprocal S) (m : i ∈ vertices S B \ I) : #(incident S B i) = 1 := by
  by_contra ng
  have c := sum_lt_sum (s := vertices S B \ I) (f := fun _ => 1)
    (fun j l => vertex_pos (mem_sdiff.mp l).1)
    ⟨i,m,lt_of_le_of_ne (vertex_pos (mem_sdiff.mp m).1) (Ne.symm ng)⟩
  rw [sum_const,d.outer o,(d.ends o p).1] at c
  exact Nat.lt_irrefl 2 c

theorem Bad.ends (o : Product F S P) (p : Paths Reciprocal S) (d : Bad F S P B) :
    ∃ I, Interval F S P B I ∧ ∃ i j, i ≠ j ∧ vertices S B \ I = {i,j} ∧
      (∀ t ∈ incident S B i, BlockEnd F S P t i) ∧
      (∀ t ∈ incident S B j, BlockEnd F S P t j) := by
  obtain ⟨I,h,k⟩ := d
  obtain ⟨i,j,n,e⟩ := card_eq_two.mp (h.ends o p).1
  have v : ∀ a ∈ vertices S B \ I, ∀ t ∈ incident S B a, BlockEnd F S P t a := by
    intro a b t m
    obtain ⟨u,l⟩ := mem_incident.mp m
    exact k _ u _ l (mem_sdiff.mp b).2
  exact ⟨I,h,i,j,n,e,v _ (by rw [e];simp),v _ (by rw [e];simp)⟩

end Representatives.Positions
