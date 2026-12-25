module

public import Gains
import all PrivateDirections

/-! Four common neighbours, with no bound on rank or on the ambient ground set. -/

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

theorem Move.sdiff_left (x : Move t u a b) (y : Move t v i j)
    (u' : d ∈ u) (v' : d ∉ v) : d = b ∨ d = i := by
  rcases x.mem.mp u' with g | g
  · exact .inl g
  exact .inr (by_contra fun e => v' (y.keep g.1 e))

theorem Move.stay_lost (x : Move t u a b) (y : Move u z b j) (g : j ∉ t) :
    Move t z a j := by
  apply Move.of_mem x.lost.1 g
  intro l
  rw [y.mem,x.mem]
  have h := x.fresh.2
  grind only

theorem Move.stay_fresh (x : Move t u a b) (y : Move u z i a) (g : i ∈ t) :
    Move t z i b := by
  apply Move.of_mem g x.fresh.2
  intro l
  rw [y.mem,x.mem]
  have h := x.lost.1
  have f := x.fresh.2
  have s : i ≠ a := fun e => x.lost.2 (e ▸ y.lost.1)
  grind only

theorem Move.common (x : Move u z d e) (su : #u = k) (sz : #z = k) (a : Avoid k u v)
    (vz : Touch k v z) : d ∉ v ∧ e ∈ v :=
  ⟨fun g => x.lost.2 ((PrivateCover.common sz (x.touch su) vz a).2
    (mem_inter.mpr ⟨x.lost.1,g⟩)),
   contactTip sz (x.touch su) (rev vz) a (mem_sdiff.mpr x.fresh)⟩

theorem Move.grid (x : Move t u a b) (y : Move t v i j) (sz : #z = k)
    (su : #u = k) (uv : Avoid k u v) (g : Move u z d e) (vz : Touch k v z) :
    (d = b ∨ d = i) ∧ (e = j ∨ e = a) := by
  have h := g.common su sz uv vz
  exact ⟨x.sdiff_left y g.lost.1 h.1,y.sdiff_left x h.2 g.fresh.2⟩

theorem Move.steps (x : Move t u a b) (y : Move t v i j) (sz : #z = k)
    (su : #u = k) (uv : Avoid k u v) (uz : Touch k u z) (vz : Touch k v z) :
    z = t ∨ Move t z a j ∨ Move t z i b ∨ Move u z i j := by
  have e : u ≠ z := fun h => disjoint_tests (rev vz) (h ▸ uv)
  have : Nonempty α := ⟨a⟩
  have g := move_touch su sz e uz
  rcases x.grid y sz su uv g vz with ⟨d|d,f|f⟩ <;> rw [d,f] at g
  · exact .inr (.inl (x.stay_lost g y.fresh.2))
  · exact .inl (g.same x.reverse)
  · exact .inr (.inr (.inr g))
  · exact .inr (.inr (.inl (x.stay_fresh g y.lost.1)))

theorem Move.lock_del (x : Move t u a b) (y : Move t z a j) (e : b ≠ j) :
    Move u z b j := by
  have g : j ∉ u := fun h => (x.mem.mp h).elim e.symm (fun s => y.fresh.2 s.1)
  apply Move.of_mem x.fresh.1 g
  intro l
  rw [x.mem,y.mem]
  have n := x.fresh.2
  grind only

theorem Move.lock_tip (x : Move t u a b) (y : Move t z i b) (e : a ≠ i) :
    Move u z i a := by
  apply Move.of_mem (x.keep y.lost.1 e.symm) x.lost.2
  intro l
  rw [x.mem,y.mem]
  have f := x.lost.1
  have n := x.fresh.2
  have s := y.lost.1
  grind only

variable [Nonempty α]

theorem Frame.grid (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (ne : u ≠ v) (hz : z ∈ F) (uz : Touch k u z) (vz : Touch k v z) :
    z = t ∨ Move t z (gone t u) (gone v t) ∨ Move t z (gone t v) (gone u t) ∨
      Move u z (gone t v) (gone v t) :=
  (h.moveTarget ht oi).steps (h.moveTarget ht oj) (h.size _ hz) (h.rep_size oi.1)
    (h.pk _ oi.1 _ oj.1 ne) uz vz

theorem Frame.triple_row (h : Frame k F M) (ht : Target F M t) (oi : Own k M t u)
    (oj : Own k M t v) (ol : Own k M t w) (uv : u ≠ v) (uw : u ≠ w)
    (vw : v ≠ w) (hz : z ∈ F) (uz : Touch k u z) (vz : Touch k v z)
    (wz : Touch k w z) : z = t := by
  have e : u ≠ z := fun j => disjoint_tests (rev vz) (j ▸ h.pk _ oi.1 _ oj.1 uv)
  have x := h.moveTarget ht oi
  have g := move_touch (h.rep_size oi.1) (h.size _ hz) e uz
  have r := x.grid (h.moveTarget ht oj) (h.size _ hz) (h.rep_size oi.1)
    (h.pk _ oi.1 _ oj.1 uv) g vz
  have s := x.grid (h.moveTarget ht ol) (h.size _ hz) (h.rep_size oi.1)
    (h.pk _ oi.1 _ ol.1 uw) g wz
  have a := r.1.resolve_right (fun ij => s.1.elim
    (fun ib => x.fresh.2 ((ib.symm.trans ij).symm ▸ (h.moveTarget ht oj).lost.1))
    (fun iw => vw (h.holes ht oj ol (ij.symm.trans iw))))
  have b := r.2.resolve_left (fun ij => s.2.elim
    (fun iw => vw (h.pins ht oj ol (ij.symm.trans iw)))
    (fun ia => (h.moveTarget ht oj).fresh.2 (ia.symm.trans ij ▸ x.lost.1)))
  rw [a,b] at g
  exact g.same x.reverse

end PrivateCover.Full
