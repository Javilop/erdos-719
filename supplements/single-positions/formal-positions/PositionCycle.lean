module

public import PositionChain

/-! With at least nine points, an undeletable four-row family has a two-way arc through a private row. If there is no directed path, at most one row can lack a private point. -/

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

theorem private_excess (o : Uniform A) (d : Reduced A) (b : #A = 4) (m : 9 ≤ #(ground A)) :
    #(plain A) + #(frequent A) ≤ 2 := by
  have := d.plain_count
  have := o.incidence_bound
  omega

theorem private_row (d : Reduced A) (b : #A = 4) (a : #(plain A) + #(frequent A) ≤ 2) :
    ∃ t ∈ A, (solo A t).Nonempty := by
  have := d.plain_count
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < #(uniquePts A))
  obtain ⟨t,i,j⟩ := mem_ground.mp (mem_unique.mp m).1
  exact ⟨t,i,x,mem_solo.mpr ⟨j,m⟩⟩

theorem private_pair (o : Uniform A) (d : Reduced A)
    (a : #(plain A) + #(frequent A) ≤ 2) (m : t ∈ A) (p : (solo A t).Nonempty) :
    ∃ u ∈ A, t ≠ u ∧ Arc A t u ∧ Arc A u t := by
  by_contra ng
  have h : ∀ x, ∃ u, x ∈ double A t → u ∈ A ∧ u ≠ t ∧ uses A x = {t,u} := by
    intro x
    by_cases q : x ∈ double A t
    · obtain ⟨u,i,j,l⟩ := other_end m q
      exact ⟨u,fun _ => ⟨i,j,l⟩⟩
    exact ⟨t,fun z => False.elim (q z)⟩
  choose f r using h
  have v : ∀ x ∈ double A t, ¬ Arc A (f x) t := by
    intro x i w
    obtain ⟨j,n,e⟩ := r x i
    exact ng ⟨_,j,n.symm,arc_solo m p j n.symm e,w⟩
  have g : #(double A t) ≤ #(plain A) := by
    apply card_le_card_of_injOn f
    · intro x i
      obtain ⟨j,n,e⟩ := r x i
      apply mem_plain.mpr
      refine ⟨j,not_nonempty_iff_eq_empty.mp ?_⟩
      intro c
      exact v x i (arc_solo j c m n (e.trans (pair_comm _ _)))
    intro x i y j l
    by_contra z
    have u := ((r _ i).2.2.trans (pair_comm _ _))
    have w := ((r _ j).2.2.trans (pair_comm _ _))
    rw [←l] at w
    exact v _ i (arc_double z u w)
  have := many_double o d m
  omega

theorem few_plain (o : Uniform A) (d : Reduced A) (b : #A = 4)
    (a : #(plain A) + #(frequent A) ≤ 2) (m : t ∈ A) (p : (solo A t).Nonempty)
    (j : u ∈ A) (n : t ≠ u) (h : Arc A u t) (f : ¬Good A) : #(plain A) ≤ 1 := by
  have g : double A t ⊆ t ∩ u := by
    intro x l
    obtain ⟨v,e,k,r⟩ := other_end m l
    have y : u = v := by
      by_contra ng
      exact f (arc_path o b j m e n.symm ng k.symm h (arc_solo m p e k.symm r))
    rw [y]
    exact mem_inter.mpr ⟨use_first r,use_second r⟩
  have z := (card_le_card g).trans (o.apart _ m _ j n)
  have := many_double o d m
  omega

end Representatives.Positions
