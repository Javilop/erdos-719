module

public import PositionExpansion

/-! A table-free proof for four singles. An arc t → u means two representatives of t can be chosen to avoid every row other than t and u. -/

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

def Arc (A : Family α) (t u : Row α) :=
  ∃ E ⊆ t, #E = 2 ∧ ∀ v ∈ A, v ≠ t → v ≠ u → Disjoint E v

def plain (A : Family α) := A.filter fun t => solo A t = ∅

def double (A : Family α) (t : Row α) := (t \ solo A t) \ frequent A

theorem mem_plain : t ∈ plain A ↔ t ∈ A ∧ solo A t = ∅ := mem_filter

theorem Reduced.plain_count (r : Reduced A) : #(plain A) + #(uniquePts A) = #A := by
  rw [←solo_count,plain,count_indicator,←sum_add_distrib]
  have h : ∀ t ∈ A, (if solo A t = ∅ then 1 else 0) + #(solo A t) = 1 := by
    intro t l
    have d := r _ l
    split
    · rename_i e
      rw [e,card_empty]
    rename_i e
    have n : #(solo A t) ≠ 0 := fun q => e (card_eq_zero.mp q)
    omega
  rw [sum_const_nat h,Nat.mul_one]

theorem many_double (o : Uniform A) (d : Reduced A) (h : t ∈ A) :
    3 ≤ #(double A t) + #(frequent A) := by
  have b := d _ h
  have a := card_sdiff_add_card_inter (t \ solo A t) (frequent A)
  have v := card_le_card (show (t \ solo A t) ∩ frequent A ⊆ frequent A from inter_subset_right)
  rw [card_sdiff_of_subset (show solo A t ⊆ t from inter_subset_left),o.size _ h] at a
  unfold double
  omega

theorem other_end (m : t ∈ A) (i : x ∈ double A t) :
    ∃ u ∈ A, u ≠ t ∧ uses A x = {t,u} := by
  obtain ⟨l,d⟩ := mem_sdiff.mp i
  have h := shared m l
  have k := (mem_sdiff.mp l).1
  have e : ¬3 ≤ #(uses A x) := fun j => d (mem_frequent.mpr ⟨in_ground m k,j⟩)
  obtain ⟨u,b,n⟩ := exists_mem_ne h t
  exact ⟨u,(mem_uses.mp b).1,n,near_two (mem_uses.mpr ⟨m,k⟩) b n.symm (by omega)⟩

theorem use_first (h : uses A x = {t,u}) : x ∈ t :=
  (mem_uses.mp (show t ∈ uses A x by rw [h];simp)).2

theorem use_second (h : uses A x = {t,u}) : x ∈ u :=
  (mem_uses.mp (show u ∈ uses A x by rw [h];simp)).2

theorem use_outside (h : uses A x = {t,u}) (l : v ∈ A) (m : v ≠ t) (n : v ≠ u) :
    x ∉ v := by
  intro b
  have d := mem_uses.mpr ⟨l,b⟩
  rw [h,mem_insert,mem_singleton] at d
  exact d.elim m n

theorem arc_solo (h : t ∈ A) (a : (solo A t).Nonempty) (m : u ∈ A) (n : t ≠ u)
    (b : uses A x = {t,u}) : Arc A t u := by
  obtain ⟨y,d⟩ := a
  have e := (mem_solo.mp d).1
  have l : y ≠ x := fun q => disjoint_left.mp (solo_away h m n) d (q.symm ▸ use_second b)
  refine ⟨{y,x},insert_subset e (singleton_subset_iff.mpr (use_first b)),
    card_pair_eq_two_iff.mpr l,?_⟩
  intro v r i j
  apply disjoint_left.mpr
  intro z p k
  rw [mem_insert,mem_singleton] at p
  rcases p with rfl | rfl
  · exact disjoint_left.mp (solo_away h r i.symm) d k
  exact use_outside b r i j k

theorem arc_double (d : x ≠ y) (a : uses A x = {t,u}) (b : uses A y = {t,u}) : Arc A t u := by
  refine ⟨{x,y},insert_subset (use_first a) (singleton_subset_iff.mpr (use_first b)),
    card_pair_eq_two_iff.mpr d,?_⟩
  intro v r i j
  apply disjoint_left.mpr
  intro z p k
  rw [mem_insert,mem_singleton] at p
  rcases p with rfl | rfl
  · exact use_outside a r i j k
  exact use_outside b r i j k

end Representatives.Positions
