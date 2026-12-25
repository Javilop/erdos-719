module

public import ApexMiddleCase

/-! Section 5.2. The two basic plans and the extra unit from an ordinary paid but unused edge. -/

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


theorem Matching.reject (h : Matching Q) (m : ({i,j} : Row α) ∈ Q) (n : i ≠ k) :
    ({k,j} : Row α) ∉ Q := by
  intro r
  have g := pair_ident.mp (h.equal m r (mem_insert_of_mem (mem_singleton_self _))
    (mem_insert_of_mem (mem_singleton_self _)))
  grind only

theorem flip_mem (m : ({i,j} : Row α) ∈ Q) : ({j,i} : Row α) ∈ Q := by
  rw [pair_comm];exact m

theorem Hard.spent (o : Hard F) (s : Short (star F x) a y c j k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q) (e : ({j,k} : Row α) ∈ Q) : False := by
  obtain ⟨_,_,aj,_,yc,yj,yk,_,ck,_⟩ := s.order
  apply o.spot s.bi.avoid_left p s.spent_edge (singleton_subset_iff.mpr (p.tags e)) _
    (by decide) (by omega)
  exact Free.two (Safe.single (by simp [yc,yj]) (p.disjoint.reject (flip_mem e) ck.symm))
    (Safe.single (by simp [s.order.1.symm,yk]) (p.disjoint.reject e aj.symm))

theorem Hard.free_edge (o : Hard F) (s : Short (star F x) a y c j k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q)
    (u : boundary a y c ⊆ B) (v : ({a,c} : Row α) ∉ Q) (w : ({j,k} : Row α) ∉ Q) : False := by
  obtain ⟨ay,_,_,_,yc,yj,yk,_,_,_⟩ := s.order
  apply o.spot s.bi.avoid_left p s.free_edge u _ (by decide) (by omega)
  exact Free.two (Safe.single (by simp [ay.symm,yc]) v) (Safe.single (by simp [yj,yk]) w)

theorem Hard.basic_edge (o : Hard F) (s : Short (star F x) a y c j k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q)
    (u : boundary a y c ⊆ B) (v : ({a,c} : Row α) ∉ Q) : False := by
  by_cases e : ({j,k} : Row α) ∈ Q
  · exact o.spent s p l e
  exact o.free_edge s p l u v e

theorem Hard.saved_edge (o : Hard F) (s : Short (star F x) a y c j k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q+1)
    (u : boundary a y c ⊆ B) (v : ({a,c} : Row α) ∉ Q)
    (w : ({j,k} : Row α) ∉ Q) (t : ({j,k} : Row α) ∈ B) : False := by
  obtain ⟨ay,_,_,_,yc,yj,yk,_,_,_⟩ := s.order
  apply o.spot s.bi.avoid_left p s.paid_edge _
    (Free.two (Safe.single (by simp [ay.symm,yc]) v) (Safe.single (by simp [yj,yk]) w))
    (by decide) (by omega)
  exact insert_subset (u (mem_insert_self _ _))
    (insert_subset (u (mem_insert_of_mem (mem_singleton_self _))) (singleton_subset_iff.mpr t))

theorem Hard.at_apex_edge (o : Hard F) (s : Short (star F x) a y c j k)
    (p : Desk (star F y) y {x} Q B n) (l : n ≤ 2*#Q+1) (e : ({j,k} : Row α) ∈ Q)
    (u : Adj (star F x) a y) (r : a ∉ ground Q) : False := by
  obtain ⟨_,_,_,_,yc,yj,_,_,ck,_⟩ := s.order
  apply o.spot s.bi.avoid_left p (s.at_first u) (singleton_subset_iff.mpr (p.tags e)) _
    (by decide) (by omega)
  exact Free.two (Safe.reversed r)
    (Safe.single (by simp [yc,yj]) (p.disjoint.reject (flip_mem e) ck.symm))

end Representatives.Positions.Forests.ApexProof
