module

public import PositionSpin

/-! Rotation preserves disjointness and the exact set of marked points. -/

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

theorem Spin.apart (p : Spin A B mark σ π) (m : t ∈ B) (l : u ∈ B)
    (n : t ≠ u) : Disjoint (turn B mark σ t) (turn B mark σ u) := by
  refine disjoint_left.mpr ?_
  intro x a b
  obtain ⟨i,j,k⟩ := p.turn_point m a
  obtain ⟨c,d,e⟩ := p.turn_point l b
  have h := p.part m
  have r := p.part l
  have f := p.part (p.loop.pred _ m)
  have g := p.part (p.loop.pred _ l)
  rcases k with q | q <;> rcases e with z | z
  · exact n (mark_unique p.marks h r q z)
  · apply j
    rw [mark_unique p.marks h g q z,p.loop.right _ l]
    exact c
  · apply d
    rw [mark_unique p.marks r f z q,p.loop.right _ m]
    exact i
  exact n (by rw [←p.loop.right _ m,←p.loop.right _ l,mark_unique p.marks f g q z])

theorem Spin.fits (p : Spin A B mark σ π) (m : t ∈ A) : turn B mark σ t ⊆ t := by
  unfold turn
  split
  · exact sdiff_subset
  exact p.marks.subset _ m

theorem Spin.new_marks (p : Spin A B mark σ π) : Marks A (turn B mark σ) := by
  refine ⟨fun _ h => p.fits h,?_,?_⟩
  · intro t h
    unfold turn
    split
    next m =>
      have q := (p.after m).meet p.rows p.marks h (p.part (p.loop.succ _ m))
      have e := card_sdiff_add_card_inter t (σ t)
      rw [q,p.rows.size _ h] at e
      omega
    exact p.marks.size _ h
  intro t h u l n
  by_cases a : t ∈ B
  · by_cases b : u ∈ B
    · exact p.apart a b n
    rw [show turn B mark σ u = mark u from ite_eq_right b]
    exact disjoint_left.mpr (fun _ i j => disjoint_left.mp (p.outside a l b) j (p.fits h i))
  rw [show turn B mark σ t = mark t from ite_eq_right a]
  by_cases b : u ∈ B
  · exact disjoint_left.mpr (fun _ i j => disjoint_left.mp (p.outside b h a) i (p.fits l j))
  rw [show turn B mark σ u = mark u from ite_eq_right b]
  exact p.marks.apart _ h _ l n

theorem Spin.same_union (p : Spin A B mark σ π) :
    B.biUnion (turn B mark σ) = B.biUnion mark := by
  ext x
  constructor
  · intro h
    obtain ⟨t,m,a⟩ := mem_biUnion.mp h
    rcases (p.turn_point m a).2.2 with i | i
    · exact mem_biUnion.mpr ⟨_,m,i⟩
    exact mem_biUnion.mpr ⟨_,p.loop.pred _ m,i⟩
  intro h
  obtain ⟨t,m,a⟩ := mem_biUnion.mp h
  have l := p.marks.subset _ (p.part m) a
  by_cases b : x ∈ σ t
  swap
  · exact mem_biUnion.mpr ⟨t,m,by rw [turn,ite_eq_left m];exact mem_sdiff.mpr ⟨l,b⟩⟩
  have j := p.loop.succ _ m
  have k := p.loop.succ _ j
  have w := p.loop.edges.forward _ m j
  refine mem_biUnion.mpr ⟨_,j,?_⟩
  rw [turn,ite_eq_left j]
  refine mem_sdiff.mpr ⟨b,?_⟩
  intro d
  have g := (p.after j).meet p.rows p.marks (p.part j) (p.part k)
  obtain ⟨u,i⟩ := (p.after j).2.1
  obtain ⟨v,q⟩ := (p.after j).2.2
  obtain ⟨r,s⟩ := mem_inter.mp i
  obtain ⟨c,f⟩ := mem_inter.mp q
  have ne : u ≠ v := fun z => (p.after j).1
    (mark_unique p.marks (p.part j) (p.part k) r (z.symm ▸ c))
  rcases third g.le (mem_inter.mpr ⟨p.marks.subset _ (p.part j) r,s⟩)
      (mem_inter.mpr ⟨f,p.marks.subset _ (p.part k) c⟩) ne (mem_inter.mpr ⟨b,d⟩) with z | z
  · exact (p.after m).1 (mark_unique p.marks (p.part m) (p.part j) a (z.symm ▸ r))
  exact w (mark_unique p.marks (p.part k) (p.part m) (z.symm ▸ c) a)

end Representatives.Positions
