module

public import Witness
import all PrivateDirections

/-! Control against all unpaired owners. Only the matching pin of the forced D row can obstruct a direction. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

variable [Nonempty α]

variable {Y : Scene k F M}

variable {P C : Row α → Row α}

namespace Aux
variable (g' : Aux Y t P)

theorem left_out (h : u ∈ lonely Y t P) : g'.pair.left ≠ u :=
  fun e => g'.pair.unpaired h (e ▸ (show g'.pair.left ∈ g'.pair.edge from mem_insert_self _ _))

theorem crossC (m : Own k M t u) (n : u ∉ g'.block) (e : gone t u = g'.dir) :
    gone u t ≠ g'.spur := by
  intro b
  have x := Y.frame.moveTarget g'.pair.pending.target m
  rw [e,b] at x
  apply disjoint_tests _ (flip (g'.scopeC.avoid m.1 n))
  exact x.shape.one_off g'.shapeC g'.pair.size
    (by rw [g'.c_size,card_singleton]) (by simp) (by simp)

theorem peer_tip (h : u ∈ lonely Y t P) (c : Touch k (P u) (Y.P g'.row)) :
    gone u t ≠ g'.pair.tip := by
  intro b
  have x := g'.pair.pending.solo h
  have i := g'.neighbour.1
  have m := lonely_own h
  have y := (g'.pair.pending.picks _ m).1
  have n := g'.unpaired_ne h
  have e : Link k F M u g'.row := ⟨_,_,y,i.q,c⟩
  have z := Y.frame.trial i.v_mem m.1 i.u_mem n.symm i.ne.symm (g'.left_out h).symm
    e.reverse i.link.reverse (.inl (mem_singles.mp i.right).2)
  obtain ⟨_,s,xt,yt,_⟩ := Y.frame.gain z.symm m.1 i.v_mem i.u_mem n
    (g'.left_out h).symm i.ne.symm y (Y.good _ i.right) c
  have j := (common (Y.frame.size _ s.1) xt yt (Y.frame.pk _ m.1 _ i.v_mem n)).1
  have d := x.stem.shape.distance g'.shapeU
  have l : ({gone u t} : Row α) ∩ {g'.last,g'.spur,g'.pair.bL} = ∅ := by
    exact disjoint_iff_inter_eq_empty.mp (by
      simp [b, g'.last_tip.symm, g'.spur_tip.symm,g'.pair.tip_left])
  rw [l,card_empty,g'.pair.size] at d
  have r := card_le_card (show insert g'.dir g'.pair.holes ⊆
    ({gone t u} : Row α) ∪ insert g'.dir g'.pair.holes from subset_union_right)
  rw [g'.count] at r
  omega

theorem peer_safe (h : u ∈ lonely Y t P) : Avoid k (P u) (Y.P g'.row) := by
  apply not_touch.mp
  intro e
  have x := g'.pair.pending.solo h
  have l := x.shape.close_count g'.shapeP g'.pair.size e
  rw [pair_size x.be] at l
  have s := card_le_card (show insert g'.dir g'.pair.holes ⊆
    ({gone t u,gone u (P u)} : Row α) ∪ insert g'.dir g'.pair.holes from subset_union_right)
  rw [g'.count] at s
  have a := x.shape.close_sub g'.shapeP g'.pair.size e (by rw [pair_size x.be];exact s)
  have f := a (mem_insert_self _ _)
  simp only [mem_insert,mem_singleton] at f
  have m : ({gone t u,gone u (P u)} : Row α) ∪ insert g'.dir g'.pair.holes =
      insert g'.dir g'.pair.holes :=
    (eq_of_subset_of_card_le subset_union_right (by rw [g'.count];exact l)).symm
  have y : gone t u ∈ insert g'.dir g'.pair.holes := m ▸
    (show gone t u ∈ ({gone t u,gone u (P u)} : Row α) ∪ insert g'.dir g'.pair.holes from
      mem_union_left _ (mem_insert_self _ _))
  have g := (mem_insert.mp y).resolve_right (g'.pair.other_hole h)
  have b : u ∉ g'.block := fun a => (mem_insert.mp a).elim (g'.unpaired_ne h) (g'.pair.unpaired h)
  exact f.elim (g'.crossC (lonely_own h) b g)
    (fun z => z.elim (g'.peer_tip h e) fun i => g'.pair.other_pin h (i.symm ▸ g'.pair.bL_mem))

theorem touches_corner (h : u ∈ lonely Y t P) (x : Shape t z {g'.dir,a} g'.pair.pins)
    (j : a ∈ g'.pair.holes) (c : Touch k (P u) z) :
    gone t u = g'.dir ∧ gone u (P u) = a := by
  have y := g'.pair.pending.solo h
  have i := g'.pair.other_pin h
  have s : #(({gone t u,gone u (P u)} : Row α) ∪ {g'.dir,a}) ≤ 2 := by
    by_contra ng
    exact disjoint_tests c (y.shape.separate x g'.pair.size (mem_insert_self _ _) i
      (by rw [pair_size y.be];omega))
  have eq := three_unique (pair_size y.ad)
    (pair_size (show g'.dir ≠ a from fun l => g'.dir_ok.2 (l.symm ▸ j))) s
  have l : gone t u ∈ ({g'.dir,a} : Row α) := by rw [←eq];simp
  have p := (mem_insert.mp l).resolve_right
    (fun m => g'.pair.other_hole h ((mem_singleton.mp m).symm ▸ j))
  have f : gone u (P u) ∈ ({g'.dir,a} : Row α) := by rw [←eq];simp
  exact ⟨p,mem_singleton.mp ((mem_insert.mp f).resolve_left (fun o => y.ad (p.trans o.symm)))⟩

def Safe (_g : Aux Y t P) (r : Row α) := ∀ u ∈ lonely Y t P, Avoid k (P u) r

theorem corner_choice (e : g'.spur = g'.pair.bR) : g'.Safe g'.rowC ∨ g'.Safe g'.rowJ := by
  have x := g'.shapeC
  rw [e,pair_comm g'.pair.bR] at x
  by_cases a : g'.Safe g'.rowC
  · exact .inl a
  right
  intro u h
  apply not_touch.mp
  intro b
  obtain ⟨i,j⟩ := g'.touches_corner h g'.shapeJ g'.pair.aR_mem b
  apply a
  intro v hv
  apply not_touch.mp
  intro c
  obtain ⟨d,l⟩ := g'.touches_corner hv x g'.pair.aL_mem c
  obtain rfl := Y.frame.holes g'.pair.pending.target (lonely_own h) (lonely_own hv)
    (i.trans d.symm)
  exact g'.pair.a_ne (l.symm.trans j)

theorem choose : ∃ r, g'.Pick r ∧ g'.Safe r := by
  by_cases e : g'.spur = g'.pair.bR
  · rcases g'.corner_choice e with a | a
    · exact ⟨_,.inr ⟨e,.inl rfl⟩,a⟩
    exact ⟨_,.inr ⟨e,.inr rfl⟩,a⟩
  exact ⟨_,.inl ⟨e,rfl⟩,fun _ h => g'.peer_safe h⟩

end Aux

end PrivateCover.Full
