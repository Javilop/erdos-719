module

public import ThreeMapped
import all PrivateDirections

/-! Evaluate the two mixed cases at actual rank-three labels. The pending condition rules out the coincident case at an A endpoint. -/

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

omit [Nonempty α] in
theorem replaceFirst (a' : a ≠ b) (b' : a ≠ d) (i : α) :
    replaceRow (tri a b d) a i = tri b d i :=
  (replace_left a' b' i).trans (rot _ _ _).symm

omit [Nonempty α] in
theorem replaceMid (a' : a ≠ b) (b' : b ≠ d) (i : α) :
    replaceRow (tri a b d) b i = tri a d i := by
  rw [swap,replaceFirst a'.symm b']

omit [Nonempty α] in
theorem replaceEnd (a' : a ≠ d) (b' : b ≠ d) (i : α) :
    replaceRow (tri a b d) d i = tri a b i := by
  rw [rot,replaceFirst a'.symm b'.symm]

theorem BL.mixed_diff (z : BL Y A t u v a b d e l m) (x : AL Y u w a b d e f) :
    f ≠ l ∧ f ≠ m := by
  have n : v ≠ w := fun p =>
    (Y.move z.right.single).fresh.2 (by rw [z.right.tip,p,x.right.row];simp [tri])
  have g := z.right.priv.2.2.2 _ x.right.owner n.symm
  refine ⟨fun h => disjoint_tests
    (Three.touch z.right.clean.2.2.2.2.1 (by simp [tri]) (by simp [tri])
      (by rw [x.right.row,h];simp [tri]) (by rw [x.right.row];simp [tri])) g,?_⟩
  intro h
  exact z.need.noA x.edge (z.touch x.right.owner (by rw [x.right.row];simp [tri])
    (by rw [x.right.row,h];simp [tri]))

theorem BL.mixed (z : BL Y A t u v a b d e l m) (x : AL Y u w a b d e f) :
    Scope 3 F M {u,w,v} (tri a d e) ∧ Scope 3 F M {u,w,v} (tri b d f) ∧
    ((Scope 3 F M {u,w,v} (tri a b l) ∧ Scope 3 F M {u,w,v} (tri a d m)) ∨
     (Scope 3 F M {u,w,v} (tri a b m) ∧ Scope 3 F M {u,w,v} (tri a d l))) := by
  have g := x.edge.mixed z.need.edge
  have h : Y.lost u v = Y.tip w := z.first.trans x.right.tip.symm
  have i : Y.drop v ≠ Y.lost w u := by rw [z.right.drop,x.next];exact (z.mixed_diff x).2.symm
  rw [Mixed,ite_eq_left h,ite_eq_right i] at g
  have c := z.left.clean
  simp only [CaseTwo,Seen,x.first,x.next,z.first,z.next,z.right.drop,x.right.tip,
    z.left.tip,z.left.drop] at g
  simp only [z.left.row,replaceFirst c.1 c.2.1,replaceMid c.1 c.2.2.2.1,
    replaceEnd c.2.1 c.2.2.2.1] at g
  rw [z.left.row]
  exact g

theorem BL.cross_rows (z : BL Y A t u v a b d e l m) (x : AL Y u w a b d e f)
    (n : ¬Scope 3 F M {u,v} t) :
    Scope 3 F M {u,v} (tri a b m) ∧ Scope 3 F M {u,v} (tri a l d) := by
  have j : ¬Closed Y u v := by
    intro g
    have r : w ≠ v := fun e => x.edge.tips ((congrArg Y.tip e).trans z.need.edge.2)
    exact (g w x.right.owner x.edge.1.ne.symm r).1 x.edge.1.link
  have k : ¬Closed Y v u := fun h => j h.turn
  have m' := z.turn.force (by rwa [pair_comm]) k
  rw [pair_comm] at m'
  exact ⟨z.force n j,m'⟩

theorem AL.true_mix (x : AL Y u w a b d e f) (z : TypeB Y u v)
    (s : Y.drop v = f) :
    Scope 3 F M {u,w,v} (tri a b f) ∧ Scope 3 F M {u,w,v} (tri b d e) := by
  have g := x.edge.mixed z
  rw [Mixed,ite_eq_left (agree x.edge z),ite_eq_left (s.trans x.next.symm)] at g
  have c := x.left.clean
  simp only [CaseOne,Seen,x.first,s,x.left.tip,x.left.drop] at g
  simp only [x.left.row,replaceFirst c.1 c.2.1,replaceEnd c.2.1 c.2.2.2.1] at g
  rw [x.left.row]
  exact g

end PrivateCover.Full.Three
