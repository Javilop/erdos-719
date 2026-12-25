module

public import PositionSharpGround

/-! All proper subfamilies expand by five halves. With one inserted row we gain at least three points. With both, revert the renamed row before counting the five new points. -/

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

theorem Step.no_rename (h : Step R U x D y a b) (q : B ⊆ join R U y)
    (m : insert y U ∉ B) : B ⊆ join R U x ∧ B ≠ join R U x := by
  have v : B ⊆ R := fun _ i =>
    (mem_insert.mp (q i)).resolve_left (fun e => m (e ▸ i))
  refine ⟨v.trans (subset_insert _ _),?_⟩
  intro l
  exact h.old.newRow (v (by rw [l];exact mem_insert_self _ _))

theorem Step.base_large (h : Step R U x D y a b) : Expands (join R U y) := by
  intro B q
  by_cases e : B = join R U y
  · rw [e,h.full_base,card_insert_of_notMem h.fresh,h.outer_size]
    have := h.old.critical.deficit
    omega
  by_cases m : insert y U ∈ B
  · obtain ⟨G,s,d,c,l⟩ := h.shift_mem q m
    have r := h.old.critical.proper (join G U x) (insert_subset_insert _ s) (fun i => e (l i))
    have w := h.renamed_shrink s
    rw [←d] at w
    omega
  have u := h.no_rename q m
  exact h.old.critical.proper _ u.1 u.2

theorem Step.revert_proper (h : Step R U x D y a b) (q : B ⊆ join R U y)
    (e : B ≠ join R U y) :
    ∃ G ⊆ join R U x, G ≠ join R U x ∧ #G = #B ∧ ground G ⊆ insert x (ground B) := by
  by_cases m : insert y U ∈ B
  · obtain ⟨T,s,d,c,l⟩ := h.shift_mem q m
    refine ⟨join T U x,insert_subset_insert _ s,fun i => e (l i),c,?_⟩
    rw [d,join_ground,join_ground]
    exact insert_subset_insert _ (subset_insert _ _)
  have u := h.no_rename q m
  exact ⟨_,u.1,u.2,rfl,subset_insert _ _⟩

theorem add_one (e : Expands A) (q : B ⊆ A) (c : #U = 3)
    (d : Disjoint U (ground A)) (s : U ⊆ t) :
    5 * #(insert t B) ≤ 2 * #(ground (insert t B)) := by
  have v := card_le_card (union_subset_union s (Subset.refl (ground B)))
  rw [card_union_of_disjoint (Disjoint.mono_right (ground_mono q) d),c] at v
  rw [ground_insert]
  have := e _ q
  have := card_insert_le t B
  omega

theorem Step.add_both (h : Step R U x D y a b) (q : B ⊆ join R U y)
    (e : B ≠ join R U y) : 5 * #(insert (fork D x a) (insert (fork D y b) B)) ≤
      2 * #(ground (insert (fork D x a) (insert (fork D y b) B))) := by
  obtain ⟨G,s,n,c,l⟩ := h.revert_proper q e
  have r := h.old.critical.proper _ s n
  have d := Disjoint.mono_right (ground_mono s) h.five_free
  have u : insert a (insert b (insert y D)) ∪ ground G ⊆
      ground (insert (fork D x a) (insert (fork D y b) B)) := by
    rw [ground_insert,ground_insert]
    apply union_subset
    · intro z i
      simp only [mem_insert,fork,mem_union] at i ⊢
      tauto
    apply l.trans
    intro z i
    simp only [mem_insert,fork,mem_union] at i ⊢
    tauto
  have v := card_le_card u
  rw [card_union_of_disjoint d,h.five] at v
  have := card_insert_le (fork D x a) (insert (fork D y b) B)
  have := card_insert_le (fork D y b) B
  omega

theorem subset_cases (q : B ⊆ insert t A) : B ⊆ A ∨ ∃ G ⊆ A, B = insert t G := by
  by_cases m : t ∈ B
  · exact .inr ⟨B.erase t,fun _ i =>
      (mem_insert.mp (q (mem_erase.mp i).2)).resolve_left (mem_erase.mp i).1,(insert_erase m).symm⟩
  exact .inl fun _ i => (mem_insert.mp (q i)).resolve_left (fun e => m (e ▸ i))

theorem Step.proper (h : Step R U x D y a b) : Almost (extend R U x D y a b) := by
  intro B q e
  rw [h.forks] at q e
  rcases subset_cases q with s | ⟨G,s,rfl⟩
  · rcases subset_cases s with d | ⟨T,d,rfl⟩
    · exact h.base_large _ d
    exact add_one h.base_large d (insert_face h.pair h.right) h.right_set (subset_insert _ _)
  rcases subset_cases s with d | ⟨T,d,rfl⟩
  · exact add_one h.base_large d (insert_face h.pair h.left) h.left_set (subset_insert _ _)
  exact h.add_both d (by rintro rfl;exact e rfl)

end Sharp

end Representatives.Positions
