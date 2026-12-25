module

public import PositionCopies
public import PositionExpansion

/-! A common-point condition from the earlier article. Use Hall after deleting that point. Reciprocal incidences would then force three common points. -/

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

theorem outside_point (o : Uniform A) (m : Marks A mark) (h : ∀ t ∈ A, x ∈ t)
    (l : ∀ t ∈ A, mark t ⊆ t.erase x) : NoRecip A mark := by
  intro t i u j n
  by_contra ng
  obtain ⟨r,s⟩ := not_or.mp ng
  obtain ⟨a,p,q⟩ := not_disjoint_iff.mp r
  obtain ⟨b,c,d⟩ := not_disjoint_iff.mp s
  have v := m.apart _ i _ j n
  have k : a ≠ b := fun e => disjoint_left.mp v p (e.symm ▸ c)
  have f := card_triple_eq_three_iff.mpr ⟨k,(mem_erase.mp (l _ i p)).1,(mem_erase.mp (l _ j c)).1⟩
  exact (o.apart _ i _ j n).excludes (touch_sub f
    (insert_subset (m.subset _ i p) (insert_subset d (singleton_subset_iff.mpr (h _ i))))
    (insert_subset q (insert_subset (m.subset _ j c) (singleton_subset_iff.mpr (h _ j)))))

theorem common_point (o : Uniform A) (h : ∀ t ∈ A, x ∈ t)
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) : Good A := by
  let f := fun t : Row α => t.erase x
  have p : ∀ B ⊆ A, 2 * #B ≤ #(B.biUnion f) := by
    intro B s
    by_cases q : B.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp q,card_empty,Nat.mul_zero]
      exact Nat.zero_le _
    have b : ground B ⊆ insert x (B.biUnion f) := by
      intro y j
      obtain ⟨t,i,v⟩ := mem_ground.mp j
      by_cases e : y = x
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,i,mem_erase.mpr ⟨e,v⟩⟩)
    have := (d _ s q).trans ((card_le_card b).trans (card_insert_le _ _))
    omega
  obtain ⟨mark,m,l⟩ := masked_marks (fun _ _ => erase_subset _ _) p
  exact ⟨_,m,outside_point o m h l⟩

theorem point_bound (p : Input F A J) (h : ∀ t ∈ A, x ∈ t)
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B))
    (n : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  ((common_point (input_uniform p) h d).outcome p).bound n

end Representatives.Positions
