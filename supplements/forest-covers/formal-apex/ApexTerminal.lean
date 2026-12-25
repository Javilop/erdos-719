module

public import ApexSupplies

/-! Section 6.2. The four possible orientations when the second path does not start at the common endpoint. -/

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


theorem Hard.end_tiny (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Long (link F {x}) a b i j k l w)
    (g : Short (link F {y}) a b j i z) : False := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  obtain ⟨gab,gaj,gai,gaz,gbj,gbi,gbz,gji,gjz,giz⟩ := g.order
  have r := g.take_start
  rw [pair_comm j i] at r
  apply o.trade e d h.give_next r
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl | rfl <;> simp only [pair_ident] at n <;> grind only

theorem Hard.end_edge (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Long (link F {x}) a b i j k l w)
    (g : Long (link F {y}) a b j i v z c) : False := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  obtain ⟨gab,gaj,gai,gav,gaz,gac,gbj,gbi,gbv,gbz,gbc,gji,gjv,gjz,gjc,giv,giz,gic,gvz,gvc,gzc⟩ := g.order
  have r := g.take_start
  rw [pair_comm j i] at r
  apply o.trade e d h.give_next r
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl | rfl <;> simp only [pair_ident] at n <;> grind only

theorem Hard.end_inside (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Long (link F {x}) a b i j k l w)
    (g : Long (link F {y}) a b v i j z c) : False := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  obtain ⟨gab,gav,gai,gaj,gaz,gac,gbv,gbi,gbj,gbz,gbc,gvi,gvj,gvz,gvc,gij,giz,gic,gjz,gjc,gzc⟩ := g.order
  have r := g.take_inner
  apply o.trade e d h.give_start r
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl | rfl <;> simp only [pair_ident] at n <;> grind only

theorem Hard.end_opposite (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Long (link F {x}) a b i j k l w)
    (g : Long (link F {y}) a b v j i z c) : False := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  obtain ⟨gab,gav,gaj,gai,gaz,gac,gbv,gbj,gbi,gbz,gbc,gvj,gvi,gvz,gvc,gji,gjz,gjc,giz,gic,gzc⟩ := g.order
  have r := g.take_inner
  rw [pair_comm j i] at r
  apply o.trade e d h.give_next r
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl | rfl <;> simp only [pair_ident] at n <;> grind only

end Representatives.Positions.Forests.ApexProof
