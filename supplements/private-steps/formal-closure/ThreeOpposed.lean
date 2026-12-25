module

public import ThreeClosed
import all PrivateDirections

/-! Opposite pending requests at an A pair. A third owner on one side obstructs a row on the opposite side. -/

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

structure Opp (Y : Scene 3 F M) (A : Finset (Row α)) (t s u w v p : Row α)
    (a b d e f l m g h : α) : Prop where
  edge : AL Y u w a b d e f
  left : BL Y A t u v a b d e l m
  right : BL Y A s w p f e d b g h
  owed : Owed Y A u

theorem owed_iff (z : TypeA Y u v) : Owed Y A u ↔ Owed Y A v := by
  rw [Owed,Owed,inside_pair z]

namespace Opp
variable (O : Opp Y A t s u w v p a b d e f l m g h)
include O

theorem turn : Opp Y A s t w u p v f e d b a g h l m :=
  ⟨O.edge.turn,O.right,O.left,(owed_iff O.edge.edge).mp O.owed⟩

theorem bill : Scope 3 F M {u,w} (tri b d e) :=
  Seat.scope (f := f) ⟨O.left.left,O.left.dir,O.owed,O.edge.right.owner,
    O.edge.right.row.trans (by ext;simp only [mem_tri];grind only)⟩

theorem blocks (n : ¬Scope 3 F M {u,v} t) (j : I ⊆ {w,u,p}) (i : Scope 3 F M I r)
    (x : d ∈ r) (y : m ∈ r) : False := by
  obtain ⟨q,o,g',n',_,h',_⟩ := O.left.third n
  have n₁ : q ≠ w := by
    intro g
    have e' : m ∈ w := by rw [←g,h'];simp [tri]
    have f' := O.left.mixed_diff O.edge
    have d' := O.left.diffs
    have b' := O.left.right.clean
    rw [O.edge.right.row,mem_tri] at e'
    grind only
  have n₂ : q ≠ p := by
    intro g
    have e' : d ∈ p := by rw [←g,h'];simp [tri]
    have f' := O.edge.diffs
    have d' := O.right.diffs
    rw [O.right.right.row,mem_tri] at e'
    grind only
  have v' := j (i.2 _ g' (Three.touch O.left.diffs.2.2.2.2.2
    (by rw [h'];simp [tri]) (by rw [h'];simp [tri]) y x))
  simp [n₁,n',n₂] at v'

theorem no_tip (n : ¬Scope 3 F M {u,v} t) (j : ¬Scope 3 F M {w,p} s) :
    g ≠ m := by
  intro e'
  have r := (O.right.cross_rows O.edge.turn j).2
  exact O.blocks n (by intro x i; simp only [mem_insert,mem_singleton] at i ⊢;grind only)
    r (by simp [tri]) (by rw [e'];simp [tri])

theorem alternate (n : ¬Scope 3 F M {u,v} t) (x : g = m) :
    Scope 3 F M {w,u,p} (tri f e m) := by
  obtain ⟨_,_,j⟩ := O.right.mixed O.edge.turn
  rcases j with ⟨y,_⟩ | ⟨_,y⟩
  · rw [x] at y
    exact y
  exact False.elim (O.blocks n (Subset.refl _) y (by simp [tri]) (by rw [x];simp [tri]))

end Opp

end PrivateCover.Full.Three
