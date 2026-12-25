module

public import Coordination
import all PrivateDirections

/-! For two pairs, one end of the second has two free directions. Avoiding one prescribed hole shortens the reciprocal case. -/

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

theorem prepare (a : α) (d : Wide Y t P) (s : 2 ≤ #(edges Y t P)) :
    ∃ G : Aux Y t P, G.Open ∧ G.pair.edge = D'.edge ∧ G.pair.bL ≠ a := by
  by_cases e : D'.bL = a
  · obtain ⟨i,g⟩ := D'.other.free_any d s
    obtain ⟨x,h,_,l⟩ := D'.other.select g
    exact ⟨x,l,by rw [h,D'.edge_swap],by rw [h,←e];exact D'.b_ne.symm⟩
  obtain ⟨i,g⟩ := D'.free_any d s
  obtain ⟨x,h,_,l⟩ := D'.select g
  exact ⟨x,l,by rw [h],by rw [h];exact e⟩

theorem avoid_one (a : α) (d : 2 ≤ #D'.free) :
    ∃ G : Aux Y t P, G.Open ∧ G.pair = D' ∧ G.dir ≠ a := by
  have n : ¬ D'.free ⊆ {a} := fun g =>
    (by have z := card_le_card g;rw [card_singleton] at z;omega)
  obtain ⟨i,hi,e⟩ := not_subset.mp n
  obtain ⟨g,b,c,o⟩ := D'.select hi
  exact ⟨_,o,b,fun e' => e (mem_singleton.mpr (c.symm.trans e'))⟩

theorem respond (a : α) (d : Wide Y t P) (s : 2 ≤ #(edges Y t P)) (b : 5 ≤ k) :
    ∃ G : Aux Y t P, G.Open ∧ G.pair.edge = D'.edge ∧ G.pair.tip = D'.tip ∧
      G.dir ≠ a := by
  rcases D'.free_both d s b with f | f
  · obtain ⟨x,y,z,m⟩ := D'.avoid_one a f
    exact ⟨x,y,by rw [z],by rw [z],m⟩
  obtain ⟨x,y,z,m⟩ := D'.other.avoid_one a f
  exact ⟨x,y,by rw [z,D'.edge_swap],by rw [z,D'.tip_swap],m⟩

theorem compatible (E : Duo Y t P) (n : D'.edge ≠ E.edge)
    (d : Wide Y t P) (s : 2 ≤ #(edges Y t P)) (b : 5 ≤ k) :
    ∃ L R : Raid Y t P, L.edge = D'.edge ∧ R.edge = E.edge ∧ Apart k L.rows R.rows := by
  obtain ⟨G,h,i,m⟩ := D'.prepare E.tip d s
  obtain ⟨J,g,j,y,z⟩ := E.respond G.pair.aR d s b
  have f : G.pair.edge ≠ J.pair.edge := by rwa [i,j]
  have no (x : J.dir ∈ G.pair.holes) : ¬Rim J G.pair.bL := by
    have r := (mem_insert.mp x).resolve_right (fun l => z (mem_singleton.mp l))
    have p : G.pair.left ∉ J.block := by
      intro q
      rcases mem_insert.mp q with a | l
      · exact J.outside (a ▸ mem_owners.mpr G.pair.oi)
      exact disjoint_left.mp (G.pair.disjoint J.pair f) (mem_insert_self _ _) l
    have c := J.crossC G.pair.oi p r.symm
    have o : G.pair.bL ≠ J.pair.bL := fun e => disjoint_left.mp
      (G.pair.pin_disjoint J.pair f) G.pair.bL_mem (e.symm ▸ J.pair.bL_mem)
    exact fun l => (mem_insert.mp l).elim c (fun s =>
      (mem_insert.mp s).elim (fun j => m (j.trans y)) (fun e => o (mem_singleton.mp e)))
  obtain ⟨L,R,l,r,a⟩ := Aux.pair_up h g f (fun _ x => no x)
  exact ⟨L,R,by rw [Raid.edge,l,i],by rw [Raid.edge,r,j],a⟩

end Duo

theorem Pending.not_two (g : Pending Y t P) (d : Wide Y t P) (b : 5 ≤ k)
    (s : #(edges Y t P) = 2) : False := by
  obtain ⟨A,B,n,m⟩ := card_eq_two.mp s
  obtain ⟨x,rfl⟩ := mem_edges.mp (by rw [m];simp : A ∈ edges Y t P)
  obtain ⟨y,rfl⟩ := mem_edges.mp (by rw [m];simp : B ∈ edges Y t P)
  obtain ⟨L,R,i,j,l⟩ := x.compatible y n d s.ge b
  let f := fun I => if I = x.edge then L else R
  apply Raid.impossible g f
  · intro I h
    rw [m] at h
    rcases mem_insert.mp h with rfl | e
    · simp [f,i]
    simp [f,mem_singleton.mp e,n.symm,j]
  intro I h J e ne
  simp only [m,mem_insert,mem_singleton] at h e
  rcases h with rfl|rfl <;> rcases e with rfl|rfl
  · exact False.elim (ne rfl)
  · simpa [f,n.symm] using l
  · simpa [f,n.symm] using l.flip
  exact False.elim (ne rfl)

end PrivateCover.Full
