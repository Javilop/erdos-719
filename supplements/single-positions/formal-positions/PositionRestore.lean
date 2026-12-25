module

public import PositionTwice

/-! If the subdivided family admitted one-way choices, a mark at y could be moved back to x. The only possible new conflict is ruled out by the two inserted rows. -/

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

namespace Sharp

theorem Step.middle_sub (_h : Step R U x D y a b) :
    join R U y ⊆ extend R U x D y a b := (subset_insert _ _).trans (subset_insert _ _)

theorem Step.outside_sub (h : Step R U x D y a b) :
    R ⊆ extend R U x D y a b := (subset_insert _ _).trans h.middle_sub

theorem Step.no_both (h : Step R U x D y a b) (o : Marks (extend R U x D y a b) mark)
    (n : NoRecip (extend R U x D y a b) mark) (i : t ∈ R) (j : x ∈ t)
    (p : x ∈ mark t) (q : y ∈ mark (insert y U)) : False := by
  obtain ⟨c,d,_,e⟩ := card_eq_two.mp h.pair
  have l : fork D x a ∈ extend R U x D y a b := mem_insert_self _ _
  have r : fork D y b ∈ extend R U x D y a b := mem_insert_of_mem (mem_insert_self _ _)
  have f : fork D x a = {x,c,d,a} := by
    rw [fork,e]
    ext z
    simp only [mem_insert,mem_singleton]
    tauto
  have g : fork D y b = {y,c,d,b} := by
    rw [fork,e]
    ext z
    simp only [mem_insert,mem_singleton]
    tauto
  rcases pair_uses_end o n l r h.fork_diff f g with v | v
  · have u : t ≠ fork D x a := fun e => h.new_left
      (show fork D x a ∈ join R U y by rw [←e];exact mem_insert_of_mem i)
    exact choice_excludes n (h.outside_sub i) l u j (mem_insert_self _ _) p v
  have u : insert y U ≠ fork D y b := fun e => h.new_right (by rw [←e];exact mem_insert_self _ _)
  exact choice_excludes n (h.middle_sub (mem_insert_self _ _)) r u
    (mem_insert_self _ _) (mem_insert_self _ _) q v

theorem restore_pair (s : E ⊆ insert y U) (l : #E = 2) (n : x ∉ U) :
    ∃ T ⊆ insert x U, #T = 2 ∧ T ⊆ insert x E ∧ (x ∈ T → y ∈ E) := by
  have r : E.erase y ⊆ U := by
    intro z m
    exact (mem_insert.mp (s (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1
  by_cases q : y ∈ E
  · have c := card_erase_add_one q
    exact ⟨_,insert_subset_insert x r,by rw [card_insert_of_notMem (fun m => n (r m)),c,l],
      insert_subset_insert _ (erase_subset _ _),fun _ => q⟩
  rw [erase_eq_of_notMem q] at r
  exact ⟨E,r.trans (subset_insert _ _),l,subset_insert _ _,fun h => False.elim (n (r h))⟩

theorem Step.restore (h : Step R U x D y a b) (o : Marks (extend R U x D y a b) mark)
    (n : NoRecip (extend R U x D y a b) mark) (i : t ∈ R)
    (r : T ⊆ insert x U) (s : T ⊆ insert x (mark (insert y U)))
    (f : x ∈ T → y ∈ mark (insert y U)) :
    Disjoint T t ∨ Disjoint (mark t) (insert x U) := by
  have m := h.outside_sub i
  by_cases p : x ∈ t
  · have d := h.old.simple _ i p
    by_cases q : x ∈ T
    · right
      apply disjoint_left.mpr
      intro z j l
      rcases mem_insert.mp l with rfl | l
      · exact h.no_both o n i p j (f q)
      exact disjoint_left.mp d (o.subset _ m j) l
    left
    apply disjoint_left.mpr
    intro z j l
    exact disjoint_left.mp d l ((mem_insert.mp (r j)).resolve_left (fun e => q (e ▸ j)))
  have e : insert y U ≠ t := fun z => h.renamed (z.symm ▸ i)
  rcases n _ (h.middle_sub (mem_insert_self _ _)) _ m e with d | d
  · left
    apply disjoint_left.mpr
    intro z j l
    exact disjoint_left.mp d ((mem_insert.mp (s j)).resolve_left (fun v => p (v ▸ l))) l
  right
  apply disjoint_left.mpr
  intro z j l
  rcases mem_insert.mp l with rfl | l
  · exact p (o.subset _ m j)
  exact disjoint_left.mp d j (mem_insert_of_mem l)

end Sharp

end Representatives.Positions
