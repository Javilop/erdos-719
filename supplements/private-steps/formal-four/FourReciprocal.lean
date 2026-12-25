module

public import FourSwitch
import all PrivateDirections

/-! Four owners leave no unpaired option. Choosing both centres away from the opposite tip suffices even when each has only one free direction. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Four
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 4 F M} {P : Row α → Row α}

variable {G H' : Aux Y t P}

variable {E E' : Duo Y t P}

theorem owner_count (g : Pending Y t P) :
    #(owners 4 M t) ≤ 4 := by
  refine le_trans ?_ (Y.frame.target_size g.target).le
  exact card_le_card_of_injOn (gone t)
    (fun _ a => (Y.frame.moveTarget g.target (mem_owners.mp a)).lost.1)
    (fun _ a _ b => Y.frame.holes g.target (mem_owners.mp a) (mem_owners.mp b))

theorem all_here (n : G.pair.edge ≠ H'.pair.edge) :
    owners 4 M t ⊆ G.block ∪ H'.block := by
  have g : G.pair.edge ∪ H'.pair.edge = owners 4 M t := by
    refine eq_of_subset_of_card_le (union_subset G.pair.edge_mem H'.pair.edge_mem) ?_
    rw [card_union_of_disjoint (G.pair.disjoint H'.pair n),G.pair.count,H'.pair.count]
    exact owner_count G.pair.pending
  rw [←g]
  exact union_subset_union (subset_insert _ _) (subset_insert _ _)

theorem ordinary (x : G.Open) (y : H'.Open) (n : G.pair.edge ≠ H'.pair.edge)
    (m : ¬Rim H' G.pair.bL) : False := by
  obtain ⟨L,R,i,j,b⟩ := Aux.pair_up x y n (fun _ _ => m)
  have f := (L.aux.exchange L.pick).add (R.aux.exchange R.pick) Y.frame b
  apply f.forbidden Y.frame G.pair.pending.target
  rw [i,j]
  exact all_here n

theorem reciprocal (x : G.Open) (y : H'.Open) (n : G.pair.edge ≠ H'.pair.edge)
    (h : G.pair.bL ≠ H'.pair.tip) (i : H'.pair.bL ≠ G.pair.tip) : False := by
  by_cases a : Rim H' G.pair.bL
  swap
  · exact ordinary x y n a
  by_cases b : Rim G H'.pair.bL
  swap
  · exact ordinary y x n.symm b
  obtain ⟨j,l⟩ := swapped_rim n a h
  obtain ⟨m,_⟩ := swapped_rim n.symm b i
  have r : H'.spur ≠ H'.pair.bR := fun e => disjoint_left.mp
    (G.pair.pin_disjoint H'.pair n) G.pair.bL_mem
    ((j.trans e).symm ▸ H'.pair.bR_mem)
  have f := (takeC G).add (H'.exchange (.inl ⟨r,rfl⟩)) Y.frame (switch_away n j m l)
  exact f.forbidden Y.frame G.pair.pending.target (all_here n)

theorem edge_tip (h : E.edge = E'.edge) : E.tip = E'.tip := by
  have l : E.left ∈ E'.edge := h ▸ (mem_insert_self E.left {E.right})
  rcases mem_insert.mp l with e' | e'
  · exact congrArg Y.tip e'
  exact (congrArg Y.tip (mem_singleton.mp e')).trans E'.adj.2

theorem fewer (g : Pending Y t P) (d : Wide Y t P) : #(edges Y t P) = 1 := by
  have f := g.count
  by_contra ng
  have s : #(edges Y t P) = 2 := by omega
  obtain ⟨A,B,n,m⟩ := card_eq_two.mp s
  obtain ⟨D,rfl⟩ := mem_edges.mp (by rw [m];simp : A ∈ edges Y t P)
  obtain ⟨J,rfl⟩ := mem_edges.mp (by rw [m];simp : B ∈ edges Y t P)
  obtain ⟨G,x,i,a⟩ := D.prepare J.tip d s.ge
  obtain ⟨H',y,j,b⟩ := J.prepare D.tip d s.ge
  exact reciprocal x y (by rwa [i,j]) (by rw [edge_tip j];exact a) (by rw [edge_tip i];exact b)

end PrivateCover.Full.Four
