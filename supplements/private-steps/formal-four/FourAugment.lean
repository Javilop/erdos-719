module

public import FourCorner
import all PrivateDirections

/-! The three-row exchange and the unique unpaired witness rule out a second A neighbour. -/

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

variable {E : Duo Y t P}


theorem left_out (E : Duo Y t P) : E.bL ∉ Y.P E.right :=
  fun i => E.adj.1.move.lost.2 (E.lostL.symm ▸ i)

theorem Oblique.mark (s : Oblique E w) : E.aL ∈ Y.P w :=
  s.names.2.1.symm ▸ s.arm.1.move.fresh.1

theorem Oblique.trip (s : Oblique E w) (x : TypeA Y E.left v) (n : w ≠ v) :
    Exchange 4 F M t {E.left,w,E.right} {Y.P E.right,Y.P w,cut E w} := by
  have g := s.cut_scope x n
  have a := Y.frame.size _ g.1
  have b := Y.frame.private_size s.arm.1.q
  have c := Y.frame.private_size E.adj.1.q
  have m := s.cut_move
  have p := m.keep E.one.fresh.1 s.diff
  have d := m.keep E.privL.lost.1 (by rw [←E.dropL];exact (Y.base_mem.mp s.arm.in_base).2.symm)
  have f : E.aR ∉ Y.P E.right := fun z => E.two.lost.2 (E.privR.reverse.keep z
    (fun e => E.tip_out (e ▸ E.two.lost.1)))
  have o : E.aR ∉ Y.P w := by rw [←E.dropL,←s.arm.2];exact (Y.move s.arm.1.right).lost.2
  have j := s.arm.1.pivot.bin
  have rw' := flip (avoid_of_two b s.pin s.mark (left_out E) E.privR.lost.2
    (fun e => E.one.fresh.2 (e.symm ▸ E.one.lost.1)))
  have rx := flip (avoid_of_two a p d (left_out E) f
    (fun e => E.one.fresh.2 (e.symm ▸ E.two.lost.1)))
  have wx := flip (avoid_of_two a d (m.keep s.arm.1.pivot.within s.arm.1.diff.symm)
    o s.arm.1.move.lost.2 (by rw [←E.dropL];exact s.arm.1.pivot.ad))
  refine ⟨sub_triple E.oi.1 s.arm.1.v_mem E.oj.1,?_,?_,?_,triple_pack rw' rx wx⟩
  · rw [three_size (avoids_ne c rw') (avoids_ne c rx) (avoids_ne b wx)]
    have h := card_insert_le E.left ({w,E.right} : Finset (Row α))
    have l := card_insert_le w ({E.right} : Finset (Row α))
    rw [card_singleton] at l
    omega
  · intro u e
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl | rfl | rfl
    · exact private_scope E.adj.1.q (by simp)
    · exact private_scope s.arm.1.q (by simp)
    exact g.mono (by simp)
  intro u e
  simp only [mem_insert,mem_singleton] at e
  rcases e with rfl | rfl | rfl
  · exact E.private_avoid
  · exact avoid_of_two b j s.pin E.tip_out E.one.fresh.2 E.tip_left
  exact avoid_of_two a m.fresh.1 p E.tip_out E.one.fresh.2 E.tip_left

theorem Oblique.onlyA (s : Oblique E w) (b : Big Y t P) (x : TypeA Y E.left v) : v = w := by
  by_contra ng
  have n := Ne.symm ng
  obtain ⟨G,f⟩ := aux_exists (E := E.other) (s.opposite b)
  obtain ⟨u,i⟩ := G.blocked (sole b G.pair)
  have d : gone u (P u) = E.aL := by rw [i.2.2.1,f];rfl
  have e : gone (P u) u = E.bR := by rw [i.2.2.2.1,f];rfl
  have h := s.hole x n i.1
  have g := E.pending.solo i.1
  have r : E.bL ∉ P u := by
    rw [g.outside E.one.fresh.2,e]
    exact fun j => j.elim (fun a => E.other_pin i.1 (a ▸ E.bL_mem)) E.b_ne
  have z : E.tip ∉ P u := by
    rw [g.outside E.tip_out,e]
    exact fun j => j.elim (s.other_tip i.1).symm E.tip_right
  have m := s.cut_move
  have l : Apart 4 ((lonely Y t P).image P) {Y.P E.right,Y.P w,cut E w} := by
    intro p hp q hq
    obtain ⟨j,a,rfl⟩ := mem_image.mp hp
    obtain rfl : j = u := card_le_one.mp s.scarce _ a _ i.1
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact E.other_safe i.1
    · have h' := g.aout
      have d' := g.next.lost.2
      rw [h] at h'
      rw [d] at d'
      exact flip (avoid_of_two (Y.frame.private_size s.arm.1.q)
        (Y.move s.arm.1.right).fresh.1 s.mark h' d'
        (fun a => E.one.lost.2 (a ▸ (Y.base_mem.mp s.arm.in_base).1)))
    exact flip (avoid_of_two (Y.frame.size _ (s.cut_scope x n).1) m.fresh.1
      (m.keep E.one.fresh.1 s.diff) z r E.tip_left)
  have j := E.pending.lone_exchange.add (s.trip x n) Y.frame l
  apply j.forbidden Y.frame E.pending.target
  intro p hp
  by_cases a : p ∈ paired Y t P
  · obtain ⟨_,i',h'⟩ := mem_biUnion.mp a
    rw [sole b E _ i'] at h'
    exact mem_union_right _ (by simpa only [Duo.edge,mem_insert,mem_singleton,id] using
      (show p = E.left ∨ p = w ∨ p = E.right from
        (mem_insert.mp h').imp_right fun hh => .inr (mem_singleton.mp hh)))
  exact mem_union_left _ (mem_sdiff.mpr ⟨hp,a⟩)

end PrivateCover.Full.Four
