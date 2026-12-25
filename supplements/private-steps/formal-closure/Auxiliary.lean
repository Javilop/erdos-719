module

public import PairsPending
import all PrivateDirections

/-! A B neighbour in a different direction and the three forced replacements used for exchanges. -/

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

structure Aux (Y : Scene k F M) (t : Row α) (P : Row α → Row α) where
  pair : Duo Y t P
  row : Row α
  neighbour : TypeB Y pair.left row
  diff : Y.lost pair.left row ≠ pair.bL

namespace Aux
variable (g' : Aux Y t P)

def dir (g : Aux Y t P) := Y.lost g.pair.left g.row
def spur (g : Aux Y t P) := Y.lost g.row g.pair.left
def last (g : Aux Y t P) := Y.drop g.row
def block (g : Aux Y t P) := insert g.row g.pair.edge
def rowD (g : Aux Y t P) := replaceRow g.pair.left g.pair.aR g.last
def rowC (g : Aux Y t P) := replaceRow g.pair.left g.dir g.spur
def rowJ (g : Aux Y t P) := replaceRow g.pair.right g.dir g.pair.bL

theorem distinct : g'.pair.right ≠ g'.row := by
  intro e
  exact g'.diff (by rw [←e,g'.pair.lostL])

theorem forced : Forced Y g'.pair.left g'.pair.right g'.row :=
  (g'.pair.adj.forced g'.neighbour g'.distinct).2 (fun z =>
    g'.diff (z.symm.trans g'.pair.lostL))

theorem same_tip : Y.tip g'.row = g'.pair.tip := g'.neighbour.2

theorem dir_ok : g'.dir ∈ t ∧ g'.dir ∉ g'.pair.holes := by
  obtain ⟨i,b⟩ := Y.base_mem.mp g'.neighbour.1.in_base
  have x := g'.pair.one.reverse.keep i g'.diff
  refine ⟨x,?_⟩
  intro j
  rcases mem_insert.mp j with e | e
  · exact g'.pair.one.lost.2 (e ▸ i)
  exact b ((mem_singleton.mp e).trans g'.pair.dropL.symm)

theorem spur_out : g'.spur ∉ t := by
  intro e
  have v := g'.forced.apart1
  rw [g'.pair.dropR] at v
  exact g'.neighbour.1.pivot.beyond (g'.pair.one.keep e v.symm)

theorem last_out : g'.last ∉ t := by
  intro e
  have v := (g'.pair.adj.forced g'.neighbour g'.distinct).1
  rw [g'.pair.dropR] at v
  exact g'.neighbour.drop_out (g'.pair.one.keep e v.symm)

theorem last_spur : g'.last ≠ g'.spur := fun e =>
  (Y.move g'.neighbour.1.right).lost.2 (show g'.last ∈ Y.P g'.row from e.symm ▸ g'.neighbour.1.move.fresh.1)

theorem last_tip : g'.last ≠ g'.pair.tip := fun e =>
  g'.neighbour.1.drop_out (show g'.last ∈ Y.P g'.pair.left from e.symm ▸ (Y.move g'.pair.adj.1.left).fresh.1)

theorem spur_tip : g'.spur ≠ g'.pair.tip := g'.neighbour.1.pivot.be.symm
theorem spur_left : g'.spur ≠ g'.pair.bL := fun e =>
  g'.neighbour.1.pivot.beyond (show g'.spur ∈ g'.pair.left from e.symm ▸ g'.pair.one.fresh.1)

theorem last_pins : g'.last ∉ g'.pair.pins := by
  intro f
  rcases mem_insert.mp f with e | e
  · exact g'.neighbour.drop_out (show g'.last ∈ g'.pair.left from e.symm ▸ g'.pair.one.fresh.1)
  exact g'.forced.apart2 (g'.pair.lostR.trans (mem_singleton.mp e).symm)

theorem last_left : g'.last ≠ g'.pair.bL :=
  fun e => g'.last_pins (mem_insert.mpr (.inl e))

theorem last_right : g'.last ≠ g'.pair.bR :=
  fun e => g'.last_pins (mem_insert.mpr (.inr (mem_singleton.mpr e)))

theorem moveD : Move g'.pair.left g'.rowD g'.pair.aR g'.last :=
  replace_move g'.pair.privL.lost.1 g'.neighbour.drop_out

theorem moveC : Move g'.pair.left g'.rowC g'.dir g'.spur :=
  replace_move g'.neighbour.1.pivot.within g'.neighbour.1.pivot.beyond

theorem moveJ : Move g'.pair.right g'.rowJ g'.dir g'.pair.bL := by
  have a : g'.dir ∈ g'.pair.right := g'.pair.two.keep g'.dir_ok.1
    fun e => g'.dir_ok.2 (mem_insert.mpr (.inr (mem_singleton.mpr e)))
  have b : g'.pair.bL ∉ g'.pair.right := fun m =>
    (g'.pair.two.mem.mp m).elim g'.pair.b_ne (fun i => g'.pair.one.fresh.2 i.1)
  exact replace_move a b

theorem scopeD : Scope k F M g'.block g'.rowD := by
  have s := g'.forced.rowD
  rw [g'.pair.dropL] at s
  rw [block, Duo.edge,insert_comm, pair_comm g'.row]
  exact s

theorem scopeC : Scope k F M g'.block g'.rowC := by
  rw [block,Duo.edge,insert_comm,pair_comm g'.row]
  exact g'.forced.rowC

theorem scopeJ (h : g'.spur = g'.pair.bR) : Scope k F M g'.block g'.rowJ := by
  rw [block,Duo.edge,insert_comm,pair_comm g'.row]
  have s := g'.forced.rowJ (h.trans g'.pair.lostR.symm)
  rw [g'.pair.lostL] at s
  exact s

theorem shapeD : Shape t g'.rowD g'.pair.holes {g'.last,g'.pair.bL} := by
  rw [Duo.holes,pair_comm g'.pair.aL]
  exact g'.pair.one.shape.extend g'.moveD g'.pair.two.lost.1 g'.last_out

theorem shapeC : Shape t g'.rowC {g'.dir,g'.pair.aL} {g'.spur,g'.pair.bL} :=
  g'.pair.one.shape.extend g'.moveC g'.dir_ok.1 g'.spur_out

theorem shapeJ : Shape t g'.rowJ {g'.dir,g'.pair.aR} g'.pair.pins :=
  g'.pair.two.shape.extend g'.moveJ g'.dir_ok.1 g'.pair.one.fresh.2

theorem shapeP : Shape t (Y.P g'.row) (insert g'.dir g'.pair.holes)
    {g'.spur,g'.pair.tip,g'.pair.bL} := by
  have q := g'.pair.one.shape.extend g'.pair.privL g'.pair.two.lost.1 g'.pair.tip_out
  rw [Duo.holes,pair_comm g'.pair.aL]
  exact q.extend g'.neighbour.1.move g'.dir_ok.1 g'.spur_out

theorem shapeU : Shape t g'.row (insert g'.dir g'.pair.holes)
    {g'.last,g'.spur,g'.pair.bL} := by
  have a := (Y.move g'.neighbour.1.right).reverse
  rw [g'.same_tip] at a
  have g := g'.shapeP.move_outer a g'.pair.tip_out g'.last_out
  have n : g'.pair.bL ≠ g'.pair.tip := fun c =>
    g'.pair.tip_pins (mem_insert.mpr (.inl c.symm))
  rw [erase_insert_of_ne g'.spur_tip, erase_insert (by simpa using Ne.symm n)] at g
  exact g

theorem count : #(insert g'.dir g'.pair.holes) = 3 := by
  rw [card_insert_of_notMem g'.dir_ok.2,g'.pair.hole_size]

theorem outside : g'.row ∉ owners k M t := fun e => disjoint_tests (mem_owners.mp e).2
  (g'.shapeU.outside_target g'.pair.size (by rw [g'.count];decide))

end Aux

end PrivateCover.Full
