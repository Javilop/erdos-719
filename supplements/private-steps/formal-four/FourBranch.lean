module

public import FourMixed
import all PrivateDirections

/-! Neighbour bounds at mixed edges. Coincident B directions give an edge between the outer vertices. -/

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


omit [Nonempty α] in
theorem touch_three (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : a ∈ u) (y : b ∈ u) (z : c ∈ u) (i : a ∈ v) (j : b ∈ v) (l : c ∈ v) :
    Touch 4 u v := by
  have s : ({a,b,c} : Row α) ⊆ u ∩ v := by
    intro w e
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl | rfl | rfl <;> exact mem_inter.mpr ⟨by assumption,by assumption⟩
  have g := card_le_card s
  rw [three_size ab ac bc] at g
  exact Nat.succ_le_succ g

omit [Nonempty α] in
theorem equal_of_three (m : Frame 4 F M) (p : u ∈ M) (q : v ∈ M)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x : a ∈ u) (y : b ∈ u) (z : c ∈ u) (i : a ∈ v) (j : b ∈ v) (l : c ∈ v) :
    u = v := by_contra fun ng =>
  disjoint_tests (touch_three ab ac bc x y z i j l) (m.pk _ p _ q ng)

theorem Oblique.marks (s : Oblique E w) : E.aL ∈ w ∧ E.aR ∈ w ∧ E.tip ∈ w := by
  have z := (Y.move s.arm.1.right).reverse
  refine ⟨?_,?_,?_⟩
  · rw [s.names.2.1]
    exact z.keep s.arm.1.move.fresh.1 (fun e => s.arm.1.pivot.beyond
      (e.symm ▸ (Y.base_mem.mp s.arm.in_base).1))
  · rw [←E.dropL,←s.arm.2]
    exact z.fresh.1
  exact z.keep s.arm.1.pivot.bin s.arm.tips.symm

theorem Oblique.opposite (s : Oblique E w) (b : Big Y t P) : HighB Y E.right := by
  apply another (E := E.other) (b _ _ E.other.clash)
  rintro ⟨v,z⟩
  have q : E.tip ∈ v := E.tip_swap ▸ z.marks.2.2
  have e : w = v := equal_of_three (c := E.tip) Y.frame s.arm.1.v_mem z.arm.1.v_mem E.a_ne
    (fun h => E.tip_out (h ▸ E.one.lost.1)) (fun h => E.tip_out (h ▸ E.two.lost.1))
    s.marks.1 s.marks.2.1 s.marks.2.2 z.marks.2.1 z.marks.1 q
  exact E.adj.drops (z.arm.2.symm.trans ((congrArg Y.drop e.symm).trans s.arm.2))

theorem Oblique.no_toll (s : Oblique E w) (b : Big Y t P) : #E.toll = 0 := by
  have f := E.both
  have g := toll_positive (E := E.other) b (s.opposite b)
  have := s.scarce
  omega

theorem Oblique.left (s : Oblique E w) (b : Big Y t P) (x : TypeB Y E.left v) :
    v = E.right := by
  by_cases d : Y.lost E.left v = E.bL
  · exact s.arm.other_B x E.adj (by rw [d];exact s.diff) (by rw [E.lostL];exact s.diff)
  let G : Aux Y t P := ⟨E,v,x,d⟩
  obtain ⟨u,h⟩ := G.blocked (sole b G.pair)
  have r : 0 < #E.toll := card_pos.mpr ⟨u,mem_filter.mpr ⟨h.1,h.2.2.1⟩⟩
  exact False.elim (Nat.ne_of_gt r (s.no_toll b))

theorem bridge_B (x : TypeB Y u v) (y : TypeB Y u w)
    (e : Y.lost u v = Y.lost u w) (n : v ≠ w) : TypeB Y v w := by
  refine ⟨⟨x.1.right,y.1.right,n,?_,?_⟩,y.2.trans x.2.symm⟩
  · have s : (Y.base u).erase (Y.lost u v) ⊆ v ∩ w := by
      intro i hi
      obtain ⟨f,g⟩ := mem_erase.mp hi
      exact mem_inter.mpr ⟨(x.holes g).mpr f,(y.holes g).mpr (e ▸ f)⟩
    have d := card_erase_add_one x.1.in_base
    rw [Y.base_size x.1.left] at d
    have l := card_le_card s
    have h := Y.frame.pk _ x.1.v_mem _ y.1.v_mem n
    unfold Avoid at h
    omega
  exact (Move.close_iff (Y.frame.private_size x.1.q) x.1.move y.1.move).mpr (.inl e)

theorem Oblique.right (s : Oblique E w) (b : Big Y t P) (x : TypeB Y E.right v)
    (d : Y.lost E.right v = E.bR) : v = E.left := by
  by_contra ng
  have a := bridge_B E.adj.symm x (E.lostR.trans d.symm) (Ne.symm ng)
  exact x.1.ne (s.left b a).symm

theorem Oblique.range (s : Oblique E w) (b : Big Y t P) :
    ∃ q, ∀ v, TypeB Y E.right v → v = E.left ∨ v = q := by
  obtain ⟨G,h⟩ := aux_exists (E := E.other) (s.opposite b)
  have n : TypeB Y E.right G.row := by have l := G.neighbour;rw [h] at l;exact l
  have d : Y.lost E.right G.row ≠ E.bR := by have l := G.diff;rw [h] at l;exact l
  refine ⟨G.row,fun v x => ?_⟩
  by_cases e : Y.lost E.right v = E.bR
  · exact .inl (s.right b x e)
  exact .inr (unique_other (E := E.other) b (by have := E.both;have := s.scarce;omega) x n e d)

end PrivateCover.Full.Four
