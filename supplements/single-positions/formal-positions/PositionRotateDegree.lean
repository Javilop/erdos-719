module

public import PositionRotate

/-! A new reciprocal neighbor on the old cycle must be two steps away in both directions. Each old cycle vertex therefore has degree at most one. -/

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

variable {σ π : Row α → Row α}

theorem Spin.internal (p : Spin A B mark σ π) (m : t ∈ B) (h : u ∈ A)
    (q : Mutual (turn B mark σ) t u) : u ∈ B := by
  by_contra ng
  obtain ⟨x,a⟩ := q.2.2
  obtain ⟨b,c⟩ := mem_inter.mp a
  rw [turn,ite_eq_right ng] at b
  exact disjoint_left.mp (p.outside m h ng) b c

theorem Spin.not_next (p : Spin A B mark σ π) (m : t ∈ B)
    (q : Mutual (turn B mark σ) t u) : σ t ≠ u := by
  rintro rfl
  obtain ⟨x,a⟩ := q.2.1
  obtain ⟨b,c⟩ := mem_inter.mp a
  exact (p.turn_point m b).2.1 c

theorem Spin.opposite (p : Spin A B mark σ π) (m : t ∈ B) (l : u ∈ B)
    (q : Mutual (turn B mark σ) t u) : π t = σ u := by
  obtain ⟨x,a⟩ := q.2.1
  obtain ⟨b,c⟩ := mem_inter.mp a
  have n := p.not_next m q
  have v := p.not_next l q.symm
  have h := p.part m
  have r := p.part l
  have f := p.part (p.loop.pred _ m)
  have g := p.part (p.loop.pred _ l)
  have k := p.part (p.loop.succ _ l)
  rcases (p.turn_point m b).2.2 with i | i <;> rcases p.split l c with j | j | j
  · exact False.elim (q.1 (mark_unique p.marks h r i j))
  · exact False.elim (n (by rw [mark_unique p.marks h g i j,p.loop.right _ l]))
  · exact False.elim (v (mark_unique p.marks k h j i))
  · exact False.elim (v (by rw [←mark_unique p.marks f r i j,p.loop.right _ m]))
  · exact False.elim (q.1
      (by rw [←p.loop.right _ m,←p.loop.right _ l,mark_unique p.marks f g i j]))
  exact mark_unique p.marks f k i j

theorem Spin.less (p : Spin A B mark σ π) (m : t ∈ B) :
    #(neighbours (Mutual (turn B mark σ)) A t) ≤ 1 ∧
    2 ≤ #(neighbours (Mutual mark) A t) := by
  constructor
  · apply card_le_one.mpr
    intro u a v b
    obtain ⟨h,q⟩ := mem_neighbours.mp a
    obtain ⟨l,r⟩ := mem_neighbours.mp b
    have d := p.internal m h q
    have e := p.internal m l r
    exact p.loop.edges.inject d e ((p.opposite m d q).symm.trans (p.opposite m e r))
  have b : {σ t,π t} ⊆ neighbours (Mutual mark) A t :=
    insert_subset (mem_neighbours.mpr ⟨p.part (p.loop.succ _ m),p.after m⟩)
      (singleton_subset_iff.mpr (mem_neighbours.mpr ⟨p.part (p.loop.pred _ m),p.before m⟩))
  exact (card_pair_eq_two_iff.mpr (p.different m)).ge.trans (card_le_card b)

theorem Spin.weak (p : Spin A B mark σ π) (m : t ∈ A) :
    #(neighbours (Mutual (turn B mark σ)) A t) ≤ #(neighbours (Mutual mark) A t) := by
  by_cases b : t ∈ B
  · exact (p.less b).1.trans ((show 1 ≤ 2 by decide).trans (p.less b).2)
  apply card_le_card
  intro u a
  obtain ⟨h,q⟩ := mem_neighbours.mp a
  have n : u ∉ B := fun l => b (p.internal l m q.symm)
  rw [Mutual,turn,ite_eq_right b,turn,ite_eq_right n] at q
  exact mem_neighbours.mpr ⟨h,q⟩

end Representatives.Positions
