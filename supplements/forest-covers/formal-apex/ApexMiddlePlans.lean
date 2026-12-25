module

public import ApexSelection

/-! The middle c. If x is missed, pack xyt and a spoke at the other exceptional point. If x is matched, gain one unit. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions.Forests.ApexProof
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F G D A B T J R Q M P E L U : Family α}
  {W X Y Z C H I K V S t u p q r s : Row α}
  {a b c d e f g h i j k l x y z v w a' b' c' x' y' : α} {m n : ℕ}


theorem Safe.reversed (n : v ∉ ground Q) : Safe Q y {v,y} := by
  rw [pair_comm]
  exact Safe.mixed n

def Preferred (G : Family α) (a y c : α) (Q : Family α) :=
  (Adj G a y ∧ a ∉ ground Q) ∨ (¬Adj G a y ∧ c ∉ ground Q)

theorem Preferred.more (h : Preferred G a y c Q) (q : R ⊆ Q) : Preferred G a y c R :=
  h.imp (fun ⟨i,j⟩ => ⟨i,away_mono j q⟩) (fun ⟨i,j⟩ => ⟨i,away_mono j q⟩)

theorem Hard.middle_a (o : Hard F) (s : Short (star F x) a y i c k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q)
    (r : Adj (star F x) a y) (m : a ∉ ground Q) (e : ({c,i} : Row α) ∉ Q) : False := by
  apply o.spot s.bi.avoid_left p (s.at_apex r) (empty_subset _) _ (by decide) (by omega)
  apply Free.two (Safe.reversed m)
  rw [pair_comm]
  exact Safe.single (by simp [s.bi.1,s.order.2.2.2.2.2.1]) e

theorem Hard.middle_c (o : Hard F) (s : Short (star F x) a y i c k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q)
    (r : ¬Adj (star F x) a y) (m : c ∉ ground Q) (e : ({a,i} : Row α) ∉ Q) : False := by
  have t : Adj (star F x) y c :=
    s.right.resolve_right (fun k => r k.1.flip)
  apply o.spot s.bi.avoid_left p (s.at_parent t) (empty_subset _) _ (by decide) (by omega)
  exact Free.two (Safe.mixed m) (Safe.single (by simp [s.bi.1,s.order.1.symm]) e)

theorem Hard.middle_free (o : Hard F) (s : Short (star F x) a y i c k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q)
    (t : Preferred (star F x) a y c Q) : False := by
  rcases t with ⟨u,v⟩ | ⟨u,v⟩
  · rcases p.disjoint.alternative (a := c) s.ends with e | e
    · exact o.middle_a s p l u v e
    exact o.middle_a s.reverse p l u v e
  rcases p.disjoint.alternative (a := a) s.ends with e | e
  · exact o.middle_c s p l u v e
  exact o.middle_c s.reverse p l u v e

theorem Hard.middle_used (o : Hard F) (s : Short (star F x) a y i c k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q+1)
    (t : Preferred (star F x) a y c Q) (u : boundary a y c ⊆ B)
    (f : i ∉ ground Q) (e : ({a,c} : Row α) ∉ Q) : False := by
  by_cases r : Adj (star F x) a c
  · apply o.spot s.bi.avoid_left p (s.pay_mid r) u _ (by decide) (by omega)
    exact Free.two (Safe.mixed f) (Safe.single (by simp [s.order.1.symm,s.order.2.2.2.2.2.1]) e)
  have g : a ∉ ground Q := t.elim And.right (fun k => False.elim (k.1 (s.left.resolve_left r).1))
  apply o.spot s.bi.avoid_left p (s.pay_last r) u _ (by decide) (by omega)
  exact Free.two (Safe.mixed f)
    (Safe.single (by simp [s.order.1.symm,s.bk.1]) (not_in_left g))

end Representatives.Positions.Forests.ApexProof
