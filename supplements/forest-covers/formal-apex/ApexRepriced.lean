module

public import ApexEndpointPlans

/-! Section 5.2. Additional plans with an absent middle, or with a recycled payment incident to the selected edge. -/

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


theorem Short.hidden_both (h : Short G a b i j k) (p : ¬Adj G b j) :
    Adj G a b ∧ Adj G a j := by
  obtain ⟨f,g⟩ := h.right.resolve_left p
  exact ⟨f.flip,g⟩

theorem Hard.hidden_edge (o : Hard F) (s : Short (star F x) a y c j k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q+1)
    (u : boundary a y c ⊆ B) (v : j ∉ ground (star F y))
    (w : a ∉ ground Q ∨ c ∉ ground Q) : False := by
  have t : ¬Adj (star F x) y j := fun b => v (b.shift o.size).right
  obtain ⟨g,f⟩ := s.hidden_both t
  have r := away_mono v p.subset
  obtain ⟨ay,_,_,_,yc,yj,_,_,_,_⟩ := s.order
  rcases w with r' | r'
  · apply o.spot s.bi.avoid_left p (s.no_middle g t)
      (singleton_subset_iff.mpr (u (mem_insert_of_mem (mem_singleton_self _)))) _
      (by decide) (by omega)
    exact Free.two (Safe.reversed r') (Safe.single (by simp [yc,yj]) (not_in_right r))
  apply o.spot s.bi.avoid_left p (s.hidden f t)
    (singleton_subset_iff.mpr (u (mem_insert_self _ _))) _ (by decide) (by omega)
  exact Free.two (Safe.mixed r') (Safe.single (by simp [ay.symm,yj]) (not_in_right r))

theorem Hard.recycle_middle (o : Hard F) (s : Short (star F x) a y c j k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q+1) (e : ({j,k} : Row α) ∈ Q)
    (u : boundary a y c ⊆ B) (r : c ∉ ground Q) (w : ({y,j} : Row α) ∈ B) : False := by
  obtain ⟨ay,_,aj,ak,_,yj,yk,_,_,_⟩ := s.order
  have f : boundary a y j ⊆ B := insert_subset (u (mem_insert_self _ _))
    (singleton_subset_iff.mpr w)
  by_cases d : Adj (star F x) a j
  · apply o.spot s.bi.avoid_left p (s.pay_mid d) f _ (by decide) (by omega)
    exact Free.two (Safe.mixed r)
      (Safe.single (by simp [ay.symm,yj]) (p.disjoint.reject (flip_mem e) ak.symm))
  apply o.spot s.bi.avoid_left p (s.pay_last d) f _ (by decide) (by omega)
  exact Free.two (Safe.mixed r)
    (Safe.single (by simp [ay.symm,yk]) (p.disjoint.reject e aj.symm))

theorem Hard.recycle_last (o : Hard F) (s : Short (star F x) a y c j k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q+1) (e : ({j,k} : Row α) ∈ Q)
    (u : boundary a y c ⊆ B) (r : c ∉ ground Q) (w : ({y,k} : Row α) ∈ B) : False := by
  obtain ⟨ay,_,aj,_,_,_,yk,_,_,_⟩ := s.order
  apply o.spot s.bi.avoid_left p s.pay_end _
    (Free.two (Safe.mixed r) (Safe.single (by simp [ay.symm,yk]) (p.disjoint.reject e aj.symm)))
    (by decide) (by omega)
  exact insert_subset (u (mem_insert_of_mem (mem_singleton_self _)))
    (insert_subset w (singleton_subset_iff.mpr (p.tags e)))

end Representatives.Positions.Forests.ApexProof
