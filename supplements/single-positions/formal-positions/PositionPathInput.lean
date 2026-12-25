module

public import PositionLinear
public import PositionCopies
public import PositionMinimum

/-! The path statement on marked positions and the interval criterion for the original rows. Recompute pending rows after rotation. -/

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

theorem owner_marked (m : Marks A mark) (a : i ∈ marked A mark) :
    owner i ∈ A ∧ position mark (owner i) = i := by
  obtain ⟨t,h,rfl⟩ := mem_image.mp a
  rw [m.owner_eq h]
  exact ⟨h,rfl⟩

theorem owner_graph (m : Marks A mark) (a : i ∈ marked A mark) (b : j ∈ marked A mark) :
    Reciprocal i j ↔ Mutual mark (owner i) (owner j) := by
  obtain ⟨c,d⟩ := owner_marked m a
  obtain ⟨e,f⟩ := owner_marked m b
  rw [←mutual_parts m c e,d,f]

theorem owner_degree (m : Marks A mark) (a : I ⊆ marked A mark) (b : i ∈ I) :
    #(neighbours Reciprocal I i) ≤ #(neighbours (Mutual mark) (I.image owner) (owner i)) := by
  refine card_le_card_of_injOn owner ?_ ?_
  · intro j h
    obtain ⟨c,d⟩ := mem_neighbours.mp h
    exact mem_neighbours.mpr ⟨mem_image_of_mem _ c,(owner_graph m (a b) (a c)).mp d⟩
  intro j h k l e
  have x := (owner_marked m (a (mem_neighbours.mp h).1)).2
  have y := (owner_marked m (a (mem_neighbours.mp l).1)).2
  exact x.symm.trans ((congrArg (position mark) e).trans y)

theorem owner_sub (m : Marks A mark) (a : I ⊆ marked A mark) : I.image owner ⊆ A := by
  intro t h
  obtain ⟨i,k,rfl⟩ := mem_image.mp h
  exact (owner_marked m (a k)).1

theorem position_paths (m : Marks A mark) (d : Paths (Mutual mark) A) :
    Paths Reciprocal (marked A mark) := by
  constructor
  · intro i h
    have k := owner_sub m (Subset.refl (marked A mark))
    exact (owner_degree m (Subset.refl _) h).trans (d.1.restrict k _ (mem_image_of_mem _ h))
  intro I a b
  obtain ⟨t,l,v⟩ := d.2 _ (owner_sub m a) (b.image _)
  obtain ⟨i,h,rfl⟩ := mem_image.mp l
  exact ⟨_,h,(owner_degree m a h).trans v⟩

theorem path_input (p : Input F A J) (d : ∀ B ⊆ A, 2 * #B ≤ #(ground B)) :
    ∃ f, Marks A f ∧ Paths Reciprocal (marked A f) ∧ Product F (marked A f) (foldAll J) := by
  obtain ⟨_,m⟩ := disjoint_iff.mpr d
  obtain ⟨f,h,_,v⟩ := path_marks (input_uniform p) m
  exact ⟨f,h,position_paths h v,p.attach.attach h⟩

theorem interval_rows (p : Input F A J) (m : Marks A mark)
    (n : #A + #J = packingNumber F) :
    (∃ pick, RowAssignment F A J mark pick) ↔ ∀ B, ¬Bad F (marked A mark) (foldAll J) B := by
  have o := p.attach.attach m
  rw [←interval_criterion o (maximum_stable o (by rw [p.count,m.count,n]))]
  exact ⟨fun ⟨_,v⟩ => ⟨_,assignment_of_rows p m v⟩,fun ⟨_,h⟩ => ⟨_,rows_of_assignment p m h⟩⟩

theorem interval_bound (p : Input F A J) (m : Marks A mark) (n : #A + #J = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F + beta F (marked A mark) (foldAll J) :=
  beta_bound (p.attach.attach m) (by rw [p.count,m.count,n])

end Representatives.Positions
