module

public import ThreeArrows
import all PrivateDirections

/-! Exact forms of the A and B lines in the rank-three table. Positions are rows throughout. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Three
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 3 F M}

structure AL (Y : Scene 3 F M) (u v : Row α) (a b d e f : α) : Prop where
  edge : TypeA Y u v
  left : Ink Y u a b d e
  right : Ink Y v f e d b
  first : Y.lost u v = a
  next : Y.lost v u = f

structure BL (Y : Scene 3 F M) (A : Finset (Row α)) (t u v : Row α) (a b d e l m : α) : Prop where
  need : Need Y A t u v
  left : Ink Y u a b d e
  right : Ink Y v a l m e
  first : Y.lost u v = b
  next : Y.lost v u = l
  target : t = tri a d m

theorem AL.turn (z : AL Y u v a b d e f) : AL Y v u f e d b a :=
  ⟨z.edge.symm,z.right,z.left,z.next,z.first⟩

theorem BL.turn (z : BL Y A t u v a b d e l m) : BL Y A t v u a l m e b d :=
  ⟨z.need.turn,z.right,z.left,z.next,z.first,by rw [z.target,tri,tri,pair_comm d m]⟩

theorem AL.dir (z : AL Y u v a b d e f) : chooseDir Y u = b :=
  (chooseA z.edge).trans z.right.tip

theorem BL.dir (z : BL Y A t u v a b d e l m) : chooseDir Y u = b :=
  z.need.chooseB.trans z.first

theorem AL.novel (z : AL Y u v a b d e f) : f ∉ tri a b d ∧ f ≠ e := by
  have g := z.edge.1.external
  rwa [z.next,z.left.tip,z.left.row] at g

theorem BL.fresh (z : BL Y A t u v a b d e l m) : l ∉ tri a b d ∧ m ∉ tri a b d := by
  have g := And.intro z.need.edge.1.external.1 z.need.edge.drop_out
  rwa [z.next,z.right.drop,z.left.row] at g

theorem AL.diffs (z : AL Y u v a b d e f) :
    f ≠ a ∧ f ≠ b ∧ f ≠ d ∧ f ≠ e := by simpa [mem_tri,and_assoc] using z.novel

theorem BL.diffs (z : BL Y A t u v a b d e l m) :
    l ≠ a ∧ l ≠ b ∧ l ≠ d ∧ m ≠ a ∧ m ≠ b ∧ m ≠ d := by
  simpa [mem_tri,and_assoc] using z.fresh

theorem AL.of_edge (z : TypeA Y u v) :
    AL Y u v (Y.lost u v) (Y.tip v) (Y.drop u) (Y.tip u) (Y.lost v u) := by
  have i := Ink.make z.1.left (Y := Y)
    (short (Y.base_size z.1.left) z.1.in_base z.in_base z.1.diff.symm)
  have j := Ink.make z.1.right (Y := Y)
    (short (Y.base_size z.1.right) z.1.swap.in_base z.symm.in_base z.1.swap.diff.symm)
  rw [z.2] at j
  exact ⟨z,i,j,rfl,rfl⟩

theorem Ink.at_A (z : Ink Y u a b d e) (h : chooseDir Y u = b) (x : TypeA Y u v) :
    AL Y u v a b d e (Y.lost v u) := by
  have p := AL.of_edge x
  have g := p.dir.symm.trans h
  rw [g] at p
  obtain ⟨r,s,t⟩ := p.left.match_base z
  rwa [r,s,t] at p

theorem Ink.at_B (z : Ink Y u a b d e) (h : chooseDir Y u = b) (x : Need Y A t u v) :
    BL Y A t u v a b d e (Y.lost v u) (Y.drop v) := by
  have n := x.chooseB.symm.trans h
  have g := x.edge.1.move
  rw [n,z.alt,swap] at g
  have y := z.clean
  have q : Y.P v = tri a (Y.lost v u) e :=
    (shift y.1.symm y.2.2.2.2.1 g).trans (swap _ _ _)
  have w := Y.move x.edge.1.right |>.reverse
  rw [q,rot,x.edge.2,z.tip] at w
  have j := rep (Y.frame.private_size x.edge.1.q) q
  have p : v = tri a (Y.lost v u) (Y.drop v) :=
    (shift j.2.1.symm j.2.2.symm w).trans (rot _ _ _).symm
  have l := x.line.2
  rw [n,z.row,swap] at l
  exact ⟨x,z,⟨x.edge.1.right,p,q⟩,n,rfl,
    (shift y.1.symm y.2.2.2.1 l).trans (rot _ _ _).symm⟩

theorem Need.present (x : Need Y A t u v) :
    ∃ a b d e l m, BL Y A t u v a b d e l m := by
  obtain ⟨a,z⟩ := Ink.at_point x.edge.1.left (chosen_base Y x.edge.1.left)
  exact ⟨_,_,_,_,_,_,z.at_B rfl x⟩

theorem Ink.edgeA (x : Ink Y u a b d e) (y : Ink Y v f e d b) : TypeA Y u v := by
  have n : u ≠ v := fun h => x.clean.2.2.2.2.1
    (by rw [←x.tip,←y.tip,h])
  have g := Y.frame.pk _ x.owner _ y.owner n
  have j : d ∈ u ∩ v := mem_inter.mpr ⟨by rw [x.row];simp [tri],by rw [y.row];simp [tri]⟩
  have m := card_pos.mpr (show (u ∩ v).Nonempty from ⟨_,j⟩)
  unfold Avoid at g
  refine ⟨⟨x.single,y.single,n,by omega,?_⟩,y.drop.trans x.drop.symm⟩
  rw [x.alt,y.alt]
  exact touch x.clean.2.2.2.2.1 (by simp [tri]) (by simp [tri]) (by simp [tri]) (by simp [tri])

theorem Ink.edgeB (x : Ink Y u a b d e) (y : Ink Y v a l m e) (n : u ≠ v) : TypeB Y u v := by
  have g := Y.frame.pk _ x.owner _ y.owner n
  have j : a ∈ u ∩ v := mem_inter.mpr ⟨by rw [x.row];simp [tri],by rw [y.row];simp [tri]⟩
  have p := card_pos.mpr (show (u ∩ v).Nonempty from ⟨_,j⟩)
  unfold Avoid at g
  refine ⟨⟨x.single,y.single,n,by omega,?_⟩,y.tip.trans x.tip.symm⟩
  rw [x.alt,y.alt]
  exact touch x.clean.2.2.1 (by simp [tri]) (by simp [tri]) (by simp [tri]) (by simp [tri])

end PrivateCover.Full.Three
