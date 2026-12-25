module

public import ApexHub

/-! A short path with an absent middle shares no edge with a long path, including any long interior edge. -/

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


theorem Short.feed (h : Short G a b i j k) :
    Offer G {{a,i},{j,k}} {a,i} {i,j} {a,b} 2 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.ai h.jk ⟨aj,ak,ij,ik⟩,
    by simp,card_le_two,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair]

theorem Hard.no_aligned (o : Hard F) (e : y ∉ ground (star F x)) (d : x ≠ y)
    (h : Short (star F x) a b i j k) (g : Long (star F y) a b c i j v z) : False := by
  apply o.trade e d h.feed g.take_inner
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  obtain ⟨gab,gac,gai,gaj,gav,gaz,gbc,gbi,gbj,gbv,gbz,gci,gcj,gcv,gcz,gij,giv,giz,gjv,gjz,gvz⟩ := g.order
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl <;> simp only [pair_ident] at n <;> grind only

theorem Adj.shift (h : Adj (star F x) y z) (o : Sets 3 F) :
    Adj (star F y) x z := by
  apply link_row_pair o
  rw [insert_comm]
  exact h.row

theorem Short.inner_edge (h : Short G a b i j k) : ({i,j} : Row α) ∈ inside G a b := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  exact inside_iff.mpr ⟨h.ij.2,by simp [ai,aj],by simp [bi,bj]⟩

theorem Hard.bad_inner (o : Hard F) (e : y ∉ ground (star F x)) (d : x ≠ y)
    (h : Short (star F x) a b i j k) (g : Long (star F y) a b c f l v z)
    (u : j ∉ ground (star F b)) (p : ({i,j} : Row α) = {f,l}) : False := by
  rcases pair_ident.mp p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact o.no_aligned e d h g
  exact u (g.bj.shift o.size).right

theorem Hard.private_edge (o : Hard F) (e : y ∉ ground (star F x)) (d : x ≠ y)
    (h : Short (star F x) a b i j k) (q : HasPath (star F y) a b)
    (u : j ∉ ground (star F b)) : ({i,j} : Row α) ∉ inside (star F y) a b := by
  obtain ⟨v,q⟩ := q
  rcases q with ⟨z,l,g⟩ | ⟨c,f,z,l,g⟩
  · exact o.shorts_apart e d h g
  intro p
  have n : x ∉ ground (star F y) := fun r => e (linked r)
  rcases g.inner p with w | w | w | w
  · exact o.terminal n d.symm g ⟨_,h.begins⟩ (w ▸ h.inner_edge)
  · exact o.bad_inner e d h g u w
  · exact o.bad_inner e d h g.reverse u (w.trans (pair_comm _ _))
  exact o.terminal n d.symm g.reverse ⟨_,h.begins⟩ ((w.trans (pair_comm _ _)) ▸ h.inner_edge)

end Representatives.Positions.Forests.ApexProof
