module

public import SealSound
import all PrivateDirections

/-! Each designation fixes one direction. An ordinary neighbour uses it, or in the top case lies outside three reserved points. -/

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

open _root_.PrivateCover.Full.Finite

variable {t' : Row α}

namespace Ticket
variable (r' : Ticket Y t v)

include r' in
theorem same_direction (s' : Ticket Y t' v) : gone v t = gone v t' := by
  have g := Y.move r'.single
  obtain ⟨X,L,R,i,j,b⟩ := r'.roles.place s'.roles g.lost.1 g.fresh.2
  obtain ⟨a,c⟩ := widths r'
  obtain ⟨d,e⟩ := widths s'
  rw [a,c,d] at i j
  rw [e] at j
  obtain ⟨_,f⟩ := test_seals r'.book s'.book
  obtain ⟨_,z⟩ := zoom_ok f i j
  rw [coincide,Bool.or_eq_true] at z
  have x := primary b
  have y := secondary b
  exact (x.dir.inj y.dir).mp (beq_iff_eq.mp (z.resolve_right
    (fun p => (two_seals x y).refute p)))

theorem last_ne (x : Adj Y v w) : w ≠ r'.last := by
  intro e
  have z := r'.info.A.no_extra r'.info.B r'.info.distinct r'.owners_ne
  rw [← e] at z
  exact disjoint_tests x.touch z

include r' in
theorem at_B (x : TypeB Y v w) : Y.lost v w = gone v t := by
  have g := Y.move r'.single
  obtain ⟨X,L,R,i,j,b⟩ := r'.roles.place x.roles g.lost.1 g.fresh.2
  obtain ⟨a,c⟩ := widths r'
  rw [a,c] at i j
  obtain ⟨_,f⟩ := test_nearB r'.book
  obtain ⟨_,z⟩ := zoom_ok f i j
  have s := primary b
  have y := s.hub.row_B x b.otherLeft.head b.otherRight.head b.otherRight.next
  have m := s.hub.named_B x b.otherLeft.head b.otherRight.head b.otherRight.next
  simp only [leftB,Bool.or_eq_true,beq_iff_eq] at z
  exact (b.otherLeft.head.inj s.dir).mp
    ((z.resolve_right (fun p => (one_seal s m).refute p)).resolve_left
      (mt (y.equal s.other).mpr (r'.last_ne x.1)))

theorem at_A (x : TypeA Y v w) :
    r'.book = false ∧ Y.tip w ≠ gone v t ∧ Y.tip w ≠ r'.middle ∧ Y.tip w ≠ r'.cut := by
  have g := Y.move r'.single
  obtain ⟨X,L,R,i,j,b⟩ := r'.roles.place x.roles g.lost.1 g.fresh.2
  obtain ⟨a,c⟩ := widths r'
  rw [a,c] at i j
  obtain ⟨_,f⟩ := test_nearA r'.book
  obtain ⟨_,z⟩ := zoom_ok f i j
  have s := primary b
  have y := s.hub.row_A x b.otherLeft.head b.otherLeft.next b.otherRight.head
  have m := s.hub.named_A x b.otherLeft.head b.otherLeft.next b.otherRight.head
  simp only [leftA,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at z
  obtain ⟨h,n⟩ := (z.resolve_right (fun p => (one_seal s m).refute p)).resolve_left
      (mt (y.equal s.other).mpr (r'.last_ne x.1))
  have p := b.otherLeft.next.inj s.dir
  have q := b.otherLeft.next.inj s.middle
  have l := b.otherLeft.next.inj s.cut
  have e : L.getD 1 0 ∉ [4,8,16] := by
    rw [h] at n
    exact n
  have he : L.getD 1 0 ≠ 4 ∧ L.getD 1 0 ≠ 8 ∧ L.getD 1 0 ≠ 16 := by simpa using e
  rw [h] at p q l
  exact ⟨h,mt p.mpr he.1,mt q.mpr he.2.1,mt l.mpr he.2.2⟩

end Ticket

theorem Special.same_direction {t' : Row α} (x : Special k F M t v)
    (y : Special k F M t' v) : gone v t = gone v t' :=
  (x.ticket (Frame.scene (by obtain ⟨_,_,_,_,_,_,e⟩ := x;exact e.A.frame))).elim
    (fun p => p.same_direction (Classical.choice (y.ticket _)))

end PrivateCover.Full
