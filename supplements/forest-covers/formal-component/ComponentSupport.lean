module

public import ComponentGraph

/-! Growing along a pair edge adds at most two points. A support deficit in a nonempty subfamily would persist all the way to its component. -/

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

theorem add_support (m : t ∈ C) (k : #u = 4) (q : PairEdge t u) :
    #(ground (insert u C)) ≤ #(ground C) + 2 := by
  have a : #(t ∩ u) ≤ #(u ∩ ground C) :=
    card_le_card (fun _ x => mem_inter.mpr ⟨(mem_inter.mp x).2,in_ground m (mem_inter.mp x).1⟩)
  have f := card_union_add_card_inter u (ground C)
  rw [ground,biUnion_insert]
  change #(u ∪ ground C) ≤ #(ground C) + 2
  unfold PairEdge at q
  omega

theorem connected_hall (o : ∀ t ∈ B, #t = 4) (p : ConnectedBy PairEdge B)
    (h : 2 * #B ≤ #(ground B)) : ∀ C ⊆ B, 2 * #C ≤ #(ground C) := by
  intro C m
  by_contra! ng
  let L := B.powerset.filter fun Y => #(ground Y) < 2 * #Y
  have v : L.Nonempty := ⟨C,mem_filter.mpr ⟨mem_powerset.mpr m,ng⟩⟩
  obtain ⟨D,a,k⟩ := exists_maximal v
  obtain ⟨i,w⟩ := mem_filter.mp a
  have l := mem_powerset.mp i
  have b : D ≠ B := fun q => (Nat.not_lt_of_ge h) (q ▸ w)
  obtain ⟨t,s,u,j,e⟩ := p _ (Finset.ssubset_iff_subset_ne.mpr ⟨l,b⟩)
    (card_pos.mp (by omega : 0 < #D))
  obtain ⟨d,r⟩ := mem_sdiff.mp j
  have g : insert u D ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset d l),?_⟩
    have q := add_support s (o _ d) e
    rw [card_insert_of_notMem r]
    omega
  exact r (k g (subset_insert _ _) (mem_insert_self _ _))

theorem component_hall (o : ∀ t ∈ A, #t = 4) (d : ComponentSize A)
    (p : Component A B) : ∀ C ⊆ B, 2 * #C ≤ #(ground C) :=
  connected_hall (fun _ m => o _ (p.subset m)) p.connected (d _ p)

theorem hall_implies_components (d : ∀ B ⊆ A, 2 * #B ≤ #(ground B)) :
    ComponentSize A := fun _ p => d _ p.subset

end Representatives.Positions
