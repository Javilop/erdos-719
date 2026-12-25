module

public import AllRanks
import all PrivateDirections

/-! A private move preserves maximal cardinality. Two such moves lose at most two of the original rows, even if a position is changed twice. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Submission
open Finset
open scoped Classical
set_option autoImplicit false

open Full

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M N I J D : Finset (Finset α)} {u v w p q : Finset α}


def nearby (k : ℕ) (F M : Finset (Finset α)) :=
  ∀ N ⊆ F, packing k N → (∀ R ⊆ F, packing k R → #R ≤ #N) →
    #(M \ N) ≤ 2 → nonemptyLists k F N

theorem private_change (sub : M ⊆ F) (pk : packing k M) (mx : Maximum k F M)
    (hu : u ∈ M) (r : replacement k F M u p) :
    changeRow M u p ⊆ F ∧ packing k (changeRow M u p) ∧ Maximum k F (changeRow M u p) ∧
      #(changeRow M u p) = #M := by
  have eq : #(changeRow M u p) = #M := by
    have e : p ∉ M.erase u := fun h => r.2.1 (mem_erase.mp h).2
    rw [changeRow,card_insert_of_notMem e,card_erase_add_one hu]
  refine ⟨insert_subset r.1 ((erase_subset _ _).trans sub),?_,
    fun _ i s => (mx _ i s).trans eq.ge,eq⟩
  intro v hv w hw ne
  rcases mem_insert.mp hv with rfl | i <;> rcases mem_insert.mp hw with rfl | j
  · exact False.elim (ne rfl)
  · exact r.2.2.2 _ (mem_erase.mp j).2 (mem_erase.mp j).1
  · exact flip (r.2.2.2 _ (mem_erase.mp i).2 (mem_erase.mp i).1)
  exact pk _ (mem_erase.mp i).2 _ (mem_erase.mp j).2 ne

theorem distance_change (M N : Finset (Finset α)) (u p : Finset α) :
    #(M \ changeRow N u p) ≤ #(M \ N) + 1 := by
  have s : M \ changeRow N u p ⊆ insert u (M \ N) := by
    intro w e
    simp only [mem_sdiff,changeRow,mem_insert,mem_erase] at e ⊢
    grind only
  exact (card_le_card s).trans (card_insert_le _ _)

theorem nearby_passes (sub : M ⊆ F) (pk : packing k M)
    (mx : ∀ R ⊆ F, packing k R → #R ≤ #M) (test : nearby k F M) :
    passes k F M := by
  refine ⟨test M sub pk mx (by simp),?_⟩
  intro u hu p hp
  obtain ⟨a,b,c,_⟩ := private_change sub pk mx hu hp
  have f : #(M \ changeRow M u p) ≤ 1 := by
    simpa using distance_change M M u p
  refine ⟨test _ a b c (f.trans (by decide)),?_⟩
  intro v hv q hq
  obtain ⟨x,y,z,_⟩ := private_change a b c hv hq
  exact test _ x y z ((distance_change M (changeRow M u p) v q).trans (Nat.succ_le_succ f))

/-- Theorem 1 of the positive-radius paper, now proved via the weaker private-step test. -/
theorem four_radius (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (maximum : ∀ R ⊆ F, packing 4 R → #R ≤ #M) (test : nearby 4 F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ #C ≤ 3 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t :=
  four_steps size sub pk maximum (nearby_passes sub pk maximum test)

/-- The contrapositive exhibits a nearby maximum packing and an empty position in it. -/
theorem four_empty (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (maximum : ∀ R ⊆ F, packing 4 R → #R ≤ #M)
    (bad : ¬∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ #C ≤ 3 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t) :
    ∃ N ⊆ F, packing 4 N ∧ (∀ R ⊆ F, packing 4 R → #R ≤ #N) ∧
      #(M \ N) ≤ 2 ∧ ∃ u ∈ N, ¬∃ p, replacement 4 F N u p := by
  by_contra ng
  apply bad
  apply four_radius size sub pk maximum
  intro N a b c d u h
  exact by_contra fun n => ng ⟨N,a,b,c,d,u,h,n⟩

end PrivateCover.Submission
