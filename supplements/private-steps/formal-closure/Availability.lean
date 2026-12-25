module

public import Raids
import all PrivateDirections

/-! Blocked directions at the two ends of a pair require distinct unpaired owners. -/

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

namespace Duo
variable (D' : Duo Y t P)

def rival (g : Duo Y t P) := (bdirs Y g.left).erase g.bL

def toll (g : Duo Y t P) := (lonely Y t P).filter fun u => gone u (P u) = g.aR

def free (g : Duo Y t P) := g.rival.filter fun i =>
  ∃ q : Aux Y t P, q.pair = g ∧ q.dir = i ∧ q.Open

theorem rivals (d : HighB Y D'.left) : k - 3 ≤ #D'.rival := by
  have g : D'.bL ∈ bdirs Y D'.left := mem_bdirs.mpr ⟨_,D'.adj,D'.lostL.symm⟩
  have c := card_erase_add_one g
  unfold HighB at d
  unfold rival
  omega

theorem paid (i : α) : ∃ w, i ∈ D'.rival \ D'.free →
    w ∈ D'.toll ∧ ∃ q, TypeB Y D'.left q ∧ i = Y.lost D'.left q ∧ gone w t = Y.drop q := by
  by_cases e : i ∈ D'.rival \ D'.free
  · obtain ⟨a,b⟩ := mem_sdiff.mp e
    obtain ⟨n,l⟩ := mem_erase.mp a
    obtain ⟨q,y,g⟩ := mem_bdirs.mp l
    let x : Aux Y t P := ⟨D',q,y,g ▸ n⟩
    have m : ∃ u, x.Witness u := by_contra fun ng =>
      b (mem_filter.mpr ⟨a,x,rfl,g.symm,ng⟩)
    obtain ⟨w,j⟩ := m
    exact ⟨w,fun _ => ⟨mem_filter.mpr ⟨j.1,j.2.2.1⟩,q,y,g,j.2.1⟩⟩
  exact ⟨∅,fun x => False.elim (e x)⟩

theorem enough (d : HighB Y D'.left) : k - 3 ≤ #D'.toll + #D'.free := by
  choose f j using D'.paid
  have e : #(D'.rival \ D'.free) ≤ #D'.toll := by
    refine card_le_card_of_injOn f (fun _ x => (j _ x).1) ?_
    intro i hi l hl g
    obtain ⟨u,x,ix,h⟩ := (j _ hi).2
    obtain ⟨v,y,ly,r⟩ := (j _ hl).2
    have z := x.drop_inj y (h.symm.trans ((congrArg (fun w => gone w t) g).trans r))
    rw [ix,ly,z]
  have s := card_sdiff_add_card_eq_card (show D'.free ⊆ D'.rival from filter_subset _ _)
  have f := D'.rivals d
  omega

theorem both : #D'.toll + #D'.other.toll ≤ #(lonely Y t P) := by
  have e : Disjoint D'.toll D'.other.toll := disjoint_left.mpr fun _ a b =>
    D'.a_ne ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)
  rw [←card_union_of_disjoint e]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem open_count (d : Wide Y t P)
    (_s : 2 ≤ #(edges Y t P)) : 2 * #(edges Y t P) ≤ #D'.free + 3 := by
  have a := D'.pending.count
  have b := D'.enough (d _ _ D'.clash)
  have l := D'.both
  omega

theorem free_any (d : Wide Y t P) (s : 2 ≤ #(edges Y t P)) : D'.free.Nonempty :=
  card_pos.mp (by have a := D'.open_count d s;omega)

theorem free_both (d : Wide Y t P) (s : 2 ≤ #(edges Y t P)) (b : 5 ≤ k) :
    2 ≤ #D'.free ∨ 2 ≤ #D'.other.free := by
  have a := D'.pending.count
  have x := D'.enough (d _ _ D'.clash)
  have y := D'.other.enough (d _ _ D'.other.clash)
  have l := D'.both
  omega

theorem no_sole (d : Wide Y t P) (b : 5 ≤ k) (s : Sole D') : False := by
  have f : D'.free = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨q,m,_,o⟩ := (mem_filter.mp hi).2
    exact o (q.blocked (m.symm ▸ s))
  have g : D'.other.free = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨q,m,_,o⟩ := (mem_filter.mp hi).2
    exact o (q.blocked (fun j e => by rw [m,D'.edge_swap]; exact s j e))
  have a := D'.pending.count
  have x := D'.enough (d _ _ D'.clash)
  have y := D'.other.enough (d _ _ D'.other.clash)
  have l := D'.both
  rw [f,card_empty] at x
  rw [g,card_empty] at y
  omega

theorem select (e : i ∈ D'.free) : ∃ x : Aux Y t P, x.pair = D' ∧ x.dir = i ∧ x.Open :=
  (mem_filter.mp e).2

end Duo

end PrivateCover.Full
