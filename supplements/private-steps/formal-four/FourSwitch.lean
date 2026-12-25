module

public import Statements
import all PrivateDirections

/-! Rank four. If both path triples use the same three outside points, replace the first auxiliary private row by its forced C row. -/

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

theorem takeC (G : Aux Y t P) : Exchange 4 F M t G.block (G.trio G.rowC) := by
  have x := Y.frame.size _ G.scopeR.1
  have y := Y.frame.size _ G.scopeD.1
  have c : #(G.trio G.rowC) = 3 :=
    three_size (avoids_ne x G.pjD) (avoids_ne x G.pjC) (avoids_ne y G.dC)
  have f (u) (i : u ∈ G.trio G.rowC) : Scope 4 F M G.block u ∧ Avoid 4 u t := by
    simp only [Aux.trio,mem_insert,mem_singleton] at i
    rcases i with rfl | rfl | rfl
    · exact ⟨G.scopeR,G.pair.private_avoid⟩
    · exact ⟨G.scopeD,G.shapeD.outside_target G.pair.size G.pair.hole_size.ge⟩
    exact ⟨G.scopeC,G.shapeC.outside_target G.pair.size G.c_size.ge⟩
  refine ⟨sub_triple G.neighbour.1.v_mem G.pair.oi.1 G.pair.oj.1,?_,
    fun _ e' => (f _ e').1,fun _ e' => (f _ e').2,triple_pack G.pjD G.pjC G.dC⟩
  rw [c]
  exact (card_insert_le G.row G.pair.edge).trans (by rw [G.pair.count])

theorem swapped_rim (n : G.pair.edge ≠ H'.pair.edge) (a' : Rim H' G.pair.bL)
    (b' : G.pair.bL ≠ H'.pair.tip) :
    G.pair.bL = H'.spur ∧ H'.dir ≠ G.pair.aL := by
  have g : G.pair.bL ≠ H'.pair.bL := fun e => disjoint_left.mp
    (G.pair.pin_disjoint H'.pair n) G.pair.bL_mem (e.symm ▸ H'.pair.bL_mem)
  have f := (mem_insert.mp a').resolve_right (by simp [g,b'])
  refine ⟨f,fun e => H'.crossC G.pair.oi ?_ e.symm f⟩
  intro i
  rcases mem_insert.mp i with z' | z'
  · exact H'.outside (z' ▸ mem_owners.mpr G.pair.oi)
  exact disjoint_left.mp (G.pair.disjoint H'.pair n) (mem_insert_self _ _) z'

theorem switch_away (n : G.pair.edge ≠ H'.pair.edge) (a' : G.pair.bL = H'.spur)
    (b' : H'.pair.bL = G.spur) (d' : H'.dir ≠ G.pair.aL) :
    Apart 4 (G.trio G.rowC) (H'.trio (Y.P H'.row)) := by
  have p := G.pair.hole_disjoint H'.pair n
  have x := disjoint_left.mp p G.pair.aL_mem
  have m : 3 ≤ #(({G.dir,G.pair.aL} : Row α) ∪ H'.pair.holes) := by
    rw [union_comm]
    exact union_plus H'.pair.hole_size (mem_insert_of_mem (mem_singleton_self _)) x
  have j := pair_size G.spur_left
  intro u a v b
  rcases G.is_primary a with h | rfl
  · rcases H'.is_primary b with g | rfl
    · exact h.vs_primary g n
    exact h.vs_path n
  simp only [Aux.trio,mem_insert,mem_singleton] at b
  rcases b with rfl | rfl | rfl
  · exact G.shapeC.separate H'.pair.shapeR G.pair.size
      (mem_insert_self _ _) (by rw [←b'];simp [H'.pair.tip_left.symm,H'.pair.b_ne])
      (by rw [j];exact m)
  · exact G.shapeC.separate H'.shapeD G.pair.size
      (mem_insert_of_mem (mem_singleton_self _))
      (by rw [a'];simp [H'.last_spur.symm,H'.spur_left]) (by rw [j];exact m)
  apply G.shapeC.far H'.shapeP G.pair.size
  rw [j,union_comm]
  exact union_plus H'.count (mem_insert_of_mem (mem_singleton_self _)) (by simp [d'.symm,x])

end PrivateCover.Full.Four
