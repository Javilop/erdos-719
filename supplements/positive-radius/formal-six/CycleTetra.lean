module

public import CyclePrivate
import all PrivateDirections

/-! The family is induced by its triples. If a tetrahedron spans two columns at distance two, every face through those points lies in the same row. Otherwise the tetrahedron occupies a pair of successive columns. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Cycle
open Finset Submission Full
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}

variable {i j k : Ix n} {a b : Bool} {v w : Vertex n} {t u r : Cell n} {M N : System n}
  {x y : Pick}


theorem unique_across (h : (prev i,a) ∈ row j x) (g : (next i,b) ∈ row j x) :
    row j x = row i (some b) := by
  obtain rfl : j = i := common (in_range h) (in_range g)
  obtain ⟨p,q,m,_⟩ := cycle_distinct j
  cases x with
  | none => simp [mem_link,p,m] at h
  | some c =>
    simp [mem_option,q,m.symm] at g
    rw [g]

theorem three_together {z : Vertex n} (h : t ∈ tetrahedra univ (shadow (family n)))
    (d : v ∈ t) (e : w ∈ t) (f : z ∈ t) :
    ∃ i x, v ∈ row i x ∧ w ∈ row i x ∧ z ∈ row i x := by
  obtain ⟨_,m,g⟩ := mem_tetrahedra.mp h
  have b : #( {v,w,z} : Cell n) ≤ 3 := by
    have r := card_insert_le w ({z} : Cell n)
    have s := card_insert_le v ({w,z} : Cell n)
    rw [card_singleton] at r
    omega
  have l : ¬t ⊆ {v,w,z} := fun q => by have := card_le_card q; omega
  obtain ⟨p,i,j⟩ := not_subset.mp l
  have r := card_erase_add_one i
  obtain ⟨_,u,k,a⟩ := mem_shadow.mp (g _ (erase_subset p _) (by omega))
  obtain ⟨q,x,rfl⟩ := mem_family.mp k
  simp only [mem_insert,mem_singleton,not_or] at j
  exact ⟨_,_,a (mem_erase.mpr ⟨Ne.symm j.1,d⟩),a (mem_erase.mpr ⟨Ne.symm j.2.1,e⟩),
    a (mem_erase.mpr ⟨Ne.symm j.2.2,f⟩)⟩

theorem across (h : t ∈ tetrahedra univ (shadow (family n)))
    (d : (prev i,a) ∈ t) (e : (next i,b) ∈ t) : t ∈ family n := by
  have sub : t ⊆ row i (some b) := by
    intro z f
    obtain ⟨j,x,p,q,r⟩ := three_together h d e f
    rw [←unique_across p q]
    exact r
  have m := (mem_tetrahedra.mp h).2.1
  rw [eq_of_subset_of_card_le sub (by rw [row_size,m])]
  exact member i _

theorem missing_close (h : t ∈ tetrahedra univ (shadow (family n))) (l : t ∉ family n)
    (d : (i,a) ∈ t) (e : (j,b) ∈ t) : close i j := by
  obtain ⟨k,x,p,q,_⟩ := three_together h d e d
  have m := in_range p
  have z := in_range q
  rcases m with rfl | rfl | rfl
  · exact z
  · rcases z with rfl | rfl | rfl
    · exact .inr (.inr (next_prev _).symm)
    · exact .inl rfl
    exact False.elim (l (across h d e))
  rcases z with rfl | rfl | rfl
  · exact .inr (.inl (prev_next _).symm)
  · exact False.elim (l (across h e d))
  exact .inl rfl

theorem induced (n : ℕ) : tetrahedra univ (shadow (family n)) = family n := by
  apply Subset.antisymm
  · intro t h
    obtain ⟨_,m,_⟩ := mem_tetrahedra.mp h
    by_contra ng
    obtain ⟨⟨i,a⟩,d⟩ := card_pos.mp (by omega : 0 < #t)
    have far : ∀ j, t ⊆ row j none → False := by
      intro j s
      exact ng (eq_of_subset_of_card_le s (by rw [row_size,m]) ▸ member j _)
    by_cases q : ∃ b, (prev i,b) ∈ t
    · obtain ⟨b,e⟩ := q
      apply far (prev i)
      rintro ⟨j,c⟩ f
      rw [mem_link,next_prev]
      rcases missing_close h ng d f with rfl | rfl | rfl
      · exact .inr rfl
      · exact .inl rfl
      exact False.elim (ng (across h e f))
    apply far i
    rintro ⟨j,c⟩ f
    rw [mem_link]
    rcases missing_close h ng d f with rfl | rfl | rfl
    · exact .inl rfl
    · exact False.elim (q ⟨_,f⟩)
    exact .inr rfl
  intro t i
  exact mem_tetrahedra.mpr ⟨subset_univ _,family_size i,fun _ j k => mem_shadow.mpr ⟨k,t,i,j⟩⟩

end PrivateCover.Cycle
