module

public import ThreeAugment
import all PrivateDirections

/-! A third owner is determined by the two dropped points. A connected triple forces both alternative rows in the induced pair. -/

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

def Closed (_Y : Scene 3 F M) (u v : Row α) :=
  ∀ w ∈ M, w ≠ u → w ≠ v → ¬Link 3 F M u w ∧ ¬Link 3 F M v w

omit [Nonempty α] in
theorem Closed.turn (z : Closed Y u v) : Closed Y v u :=
  fun w j a b => (z w j b a).symm

theorem Need.test (x : Need Y A t u v) (g : ¬ Closed Y u v) :
    ∃ w ∈ M, u ≠ w ∧ v ≠ w ∧ Trial 3 F M u v w := by
  by_contra ng
  apply g
  intro w j a b
  have y := x.edge.1
  constructor
  · intro l
    exact ng ⟨w,j,a.symm,b.symm,Y.frame.trial y.u_mem y.v_mem j y.ne a.symm b.symm
      y.link l (.inl (mem_singles.mp y.left).2)⟩
  intro l
  exact ng ⟨w,j,a.symm,b.symm,(Y.frame.trial y.v_mem y.u_mem j y.ne.symm b.symm a.symm
    y.link.reverse l (.inl (mem_singles.mp y.right).2)).symm⟩

namespace BL

theorem touch (z : BL Y A t u v a b d e l m) (j : w ∈ M) (h : d ∈ w) (i : m ∈ w) :
    Own 3 M t w :=
  ⟨j,Three.touch z.need.edge.drops (by rw [z.right.drop];exact i)
    (by rw [z.left.drop];exact h) (by rw [z.right.drop,z.target];simp [tri])
    (by rw [z.left.drop,z.target];simp [tri])⟩

theorem spare (z : BL Y A t u v a b d e l m) (j : Own 3 M t w) (r : w ≠ u) (s : w ≠ v) :
    d ∈ w ∧ m ∈ w := by
  have y := rev j.2
  rw [z.target] at y
  rcases one y with ⟨i,p⟩ | ⟨i,p⟩ | h
  · exact False.elim (r (plus Y.frame j.1 z.left.owner z.left.clean.2.1 i p
      (by rw [z.left.row];simp [tri]) (by rw [z.left.row];simp [tri])))
  · exact False.elim (s (plus Y.frame j.1 z.right.owner z.right.clean.2.1 i p
      (by rw [z.right.row];simp [tri]) (by rw [z.right.row];simp [tri])))
  exact h

theorem triple (z : BL Y A t u v a b d e l m) (j : w ∈ M) (h : d ∈ w) (i : m ∈ w) :
    Scope 3 F M {u,v,w} t := by
  refine ⟨z.need.target.1,fun p a' x => ?_⟩
  rw [mem_insert,mem_insert,mem_singleton]
  by_cases r : p = u
  · exact .inl r
  by_cases s : p = v
  · exact .inr (.inl s)
  obtain ⟨c,q⟩ := z.spare ⟨a',x⟩ r s
  exact .inr (.inr (plus Y.frame a' j z.diffs.2.2.2.2.2 q c i h))

theorem third (z : BL Y A t u v a b d e l m) (n : ¬Scope 3 F M {u,v} t) :
    ∃ w h, w ∈ M ∧ w ≠ u ∧ w ≠ v ∧ w = tri d m h ∧ Scope 3 F M {u,v,w} t := by
  have s : ∃ w, Own 3 M t w ∧ w ≠ u ∧ w ≠ v := by
    by_contra ng
    exact n ⟨z.need.target.1,fun w j e => by
      by_contra p
      simp only [mem_insert,mem_singleton,not_or] at p
      exact ng ⟨w,⟨j,e⟩,p⟩⟩
  obtain ⟨w,j,r,f⟩ := s
  obtain ⟨i,p⟩ := z.spare j r f
  obtain ⟨h,q⟩ := pick_out (Y.frame.rep_size j.1) i p z.diffs.2.2.2.2.2.symm
  exact ⟨w,h,j.1,r,f,q,z.triple j.1 i p⟩

theorem force (z : BL Y A t u v a b d e l m) (n : ¬Scope 3 F M {u,v} t)
    (g : ¬Closed Y u v) : Scope 3 F M {u,v} (tri a b m) := by
  obtain ⟨w,j,r,s,h⟩ := z.need.test g
  obtain ⟨_,_,l',i⟩ := z.need.turn
  have x := l'.pair i
  obtain ⟨p,hp,f,c,y⟩ := Y.frame.gain h.symm x.left.1 x.right.1 j x.ne s r x.first.1
    (Y.good _ z.left.single) x.touch
  rw [pair_comm] at hp
  have o : p ≠ t := fun e => n (e ▸ hp)
  have q : Move t p (gone t v) (gone u t) := x.exit_side hp.1 f c y o
  rw [z.need.turn.line.2.reverse.gone_eq,z.need.line.2.gone_eq,z.left.drop,z.first,z.target,swap] at q
  have m' := shift z.left.clean.2.1.symm z.diffs.2.2.2.2.2.symm q
  rw [m',swap b] at hp
  exact hp

theorem choice (z : BL Y A t u v a b d e l m)
    (g : Scope 3 F M {u,v} t ∨ ¬Closed Y u v) :
    Scope 3 F M {u,v} (tri a d m) ∨ Scope 3 F M {u,v} (tri a b m) := by
  by_cases h : Scope 3 F M {u,v} t
  · exact .inl (z.target ▸ h)
  exact .inr (z.force h (g.resolve_left h))

end BL

end PrivateCover.Full.Three
