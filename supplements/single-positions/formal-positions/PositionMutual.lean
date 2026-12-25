module

public import PositionPath

/-! Reciprocal contacts on the original rows. Marks are disjoint, so every neighbor accounts for one distinct unmarked point. -/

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

def Mutual (mark : Row α → Row α) (t u : Row α) :=
  t ≠ u ∧ (mark t ∩ u).Nonempty ∧ (mark u ∩ t).Nonempty

theorem Mutual.symm (p : Mutual mark t u) : Mutual mark u t := ⟨p.1.symm,p.2.2,p.2.1⟩

omit [DecidableEq α] in
theorem mark_unique (m : Marks A mark) (h : t ∈ A) (l : u ∈ A)
    (a : x ∈ mark t) (b : x ∈ mark u) : t = u := by
  by_contra ng
  exact disjoint_left.mp (m.apart _ h _ l ng) a b

theorem Mutual.difference (m : Marks A mark) (h : t ∈ A) (l : u ∈ A)
    (p : Mutual mark t u) : ∃ x ∈ t \ mark t, x ∈ mark u := by
  obtain ⟨x,a⟩ := p.2.2
  obtain ⟨b,c⟩ := mem_inter.mp a
  exact ⟨x,mem_sdiff.mpr ⟨c,fun d => p.1 (mark_unique m h l d b)⟩,b⟩

theorem mutual_degree (o : Uniform A) (m : Marks A mark) : DegreeTwo (Mutual mark) A := by
  intro t h
  let W := neighbours (Mutual mark) A t
  have p : ∀ i : {u // u ∈ W}, ∃ x ∈ t \ mark t, x ∈ mark i.val := by
    intro i
    obtain ⟨l,d⟩ := mem_neighbours.mp i.property
    exact d.difference m h l
  choose f a b using p
  have d : #W.attach ≤ #(t \ mark t) := by
    refine card_le_card_of_injOn f (fun i _ => a i) ?_
    intro i _ j _ e
    exact Subtype.ext (mark_unique m (mem_neighbours.mp i.property).1
      (mem_neighbours.mp j.property).1 (b i) (e.symm ▸ b j))
  rw [card_attach,card_sdiff_of_subset (m.subset _ h),o.size _ h,m.size _ h] at d
  exact d

theorem Mutual.meet (o : Uniform A) (m : Marks A mark) (h : t ∈ A) (l : u ∈ A)
    (p : Mutual mark t u) : #(t ∩ u) = 2 := by
  obtain ⟨x,a⟩ := p.2.1
  obtain ⟨y,b⟩ := p.2.2
  obtain ⟨c,d⟩ := mem_inter.mp a
  obtain ⟨e,f⟩ := mem_inter.mp b
  have n : x ≠ y := fun v => p.1 (mark_unique m h l c (v.symm ▸ e))
  have k : {x,y} ⊆ t ∩ u := insert_subset (mem_inter.mpr ⟨m.subset _ h c,d⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨f,m.subset _ l e⟩))
  exact le_antisymm (o.apart _ h _ l p.1) ((card_pair_eq_two_iff.mpr n).ge.trans (card_le_card k))

theorem mutual_parts (m : Marks A mark) (h : t ∈ A) (l : u ∈ A) :
    Reciprocal (position mark t) (position mark u) ↔ Mutual mark t u := by
  constructor
  · rintro ⟨n,⟨x,a⟩,⟨y,b⟩⟩
    obtain ⟨c,d⟩ := mem_inter.mp a
    obtain ⟨e,f⟩ := mem_inter.mp b
    exact ⟨fun z => n (congrArg _ z),⟨_,mem_inter.mpr ⟨f,(mem_sdiff.mp e).1⟩⟩,
      ⟨_,mem_inter.mpr ⟨d,(mem_sdiff.mp c).1⟩⟩⟩
  intro p
  obtain ⟨x,a,b⟩ := p.difference m h l
  obtain ⟨y,c,d⟩ := p.symm.difference m l h
  exact ⟨fun e => p.1 (m.inject h l e),⟨x,mem_inter.mpr ⟨a,b⟩⟩,⟨y,mem_inter.mpr ⟨c,d⟩⟩⟩

end Representatives.Positions
