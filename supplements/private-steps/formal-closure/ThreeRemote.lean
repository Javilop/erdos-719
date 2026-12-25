module

public import ThreeExtra
import all PrivateDirections

/-! A constrained position, its pending edge and the second owner of its internal row. If the latter misses the other dropped point, all of its private rows avoid the opposite private row. -/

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

namespace BL

theorem separate (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f) :
    v ≠ w ∧ f ≠ l := by
  have n : v ≠ w := fun p =>
    (Y.move z.right.single).fresh.2 (by rw [z.right.tip,p];exact y.own.2.1)
  have x := z.right.priv.2.2.2 _ y.mem n.symm
  exact ⟨n,fun h => disjoint_tests
    (Three.touch z.right.clean.2.2.2.2.1 (by simp [tri]) (by simp [tri])
      (h ▸ y.own.2.2) y.own.2.1) x⟩

theorem outside (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f)
    (n : f ≠ m) (q : Private 3 F M w p) : Avoid 3 p (tri a l e) := by
  obtain ⟨r,j⟩ := z.separate y
  have no : w ∩ v = ∅ := by
    have d' := z.diffs
    have c := z.left.clean
    have g := z.right.clean
    have b := y.clean
    rw [y.row,z.right.row]
    ext
    simp only [mem_inter,mem_tri,notMem_empty,iff_false]
    grind only
  apply not_touch.mp
  intro i
  have sc := Y.good _ z.right.single
  rw [z.right.alt] at sc
  have tn := z.need.edge.1
  have g : Link 3 F M v w := ⟨_,_,sc.1,q,rev i⟩
  have j' := Y.frame.trial z.right.owner y.mem z.left.owner r tn.ne.symm y.ne.symm g
    tn.link.reverse (.inl (mem_singles.mp z.right.single).2)
  obtain ⟨x,h,o,s,_⟩ := Y.frame.gain j'.symm y.mem z.right.owner z.left.owner
    r.symm y.ne.symm tn.ne.symm q sc i
  have m' := (common (Y.frame.size x h.1) o s (Y.frame.pk _ y.mem _ z.right.owner r.symm)).1
  rw [no,card_empty] at m'
  contradiction

theorem two_only (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f)
    (n : f ≠ m) (q : Private 3 F M w p) (b' : i = d ∨ i = b)
    (x : Scope 3 F M {u,v} (tri a i m))
    (h : Avoid 3 p (tri b d e)) (s : Avoid 3 p (tri a i m)) : False := by
  have c := z.left.clean
  have j := z.right.clean
  have d' := z.diffs
  apply challenge4 Y.frame u v w p (tri b d e) (tri a i m) (tri a l e)
  · exact private_scope q (by simp)
  · exact y.scope.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact x.mono (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
  · exact private_scope z.right.priv (by simp)
  · exact h
  · exact s
  · exact z.outside y n q
  · exact flip (can_avoid (by simp only [mem_tri];grind only))
  · exact can_avoid (by simp only [mem_tri];grind only)
  exact can_avoid (by simp only [mem_tri];grind only)

theorem inspect (z : BL Y A t u v a b d e l m) (y : Seat Y A u w a b d e f)
    (L : Fixed Y A) (n : f ≠ m) (q : Ready F M (tri b d e) w p) (b' : i = d ∨ i = b)
    (x : Scope 3 F M {u,v} (tri a i m)) :
    p = tri e f b ∨ (p = tri d f m ∧ i = d) := by
  have c := z.left.clean
  have j := z.right.clean
  have d' := z.diffs
  have g := y.clean
  obtain ⟨o,h,r⟩ := ready_form Y (y.gap L) y.row (by simp [tri]) (by simp [tri]) q
  rw [mem_tri] at h
  rcases r with rfl | rfl
  · have a' := q.1.2.2.2 _ z.left.owner y.ne
    rw [z.left.row] at a'
    have r := shared a' (Y.frame.private_size q.1)
    simp only [mem_tri] at r
    by_cases v : o = m ∧ i = d
    · exact .inr ⟨by rw [v.1],v.2⟩
    exfalso
    exact z.two_only y n q.1 b' x
      (can_avoid (by simp only [mem_tri];grind only))
      (can_avoid (by simp only [mem_tri];grind only))
  by_cases v : o = b
  · exact .inl (by rw [v])
  exfalso
  exact z.two_only y n q.1 b' x
    (can_avoid (by simp only [mem_tri];grind only))
    (can_avoid (by simp only [mem_tri];grind only))

end BL

end PrivateCover.Full.Three
