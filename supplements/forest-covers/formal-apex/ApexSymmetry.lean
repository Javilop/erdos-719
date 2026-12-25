module

public import ApexExact

/-! Reversing the path or interchanging the exceptional vertices. -/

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


theorem Short.reverse (h : Short G a b i j k) : Short G a b k j i := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨⟨ab,ak,aj,ai,bk,bj,bi,jk.symm,ik.symm,ij.symm⟩,
    h.ak,h.bk,h.ai,h.bi,h.jk.flip,h.ij.flip,h.left,h.right,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | solve | simp | rw [pair_comm];simp

theorem Short.swap (h : Short G a b i j k) : Short G b a i j k := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨⟨ab.symm,bi,bj,bk,ai,aj,ak,ij,ik,jk⟩,
    h.bi,h.ai,h.bk,h.ak,h.ij,h.jk,h.right,h.left,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | solve | simp | rw [pair_comm];simp

theorem Long.reverse (h : Long G a b i j k l w) : Long G a b w l k j i := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  refine ⟨⟨ab,aw,al,ak,aj,ai,bw,bl,bk,bj,bi,lw.symm,kw.symm,jw.symm,iw.symm,kl.symm,jl.symm,il.symm,jk.symm,ik.symm,ij.symm⟩,
    h.aw,h.bw,h.al,h.bl,h.aj,h.bj,h.ai,h.bi,h.lw.flip,h.kl.flip,h.jk.flip,h.ij.flip,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | solve | simp | rw [pair_comm];simp

theorem Long.swap (h : Long G a b i j k l w) : Long G b a i j k l w := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  refine ⟨⟨ab.symm,bi,bj,bk,bl,bw,ai,aj,ak,al,aw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩,
    h.bi,h.ai,h.bj,h.aj,h.bl,h.al,h.bw,h.aw,h.ij,h.jk,h.kl,h.lw,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

end Representatives.Positions.Forests.ApexProof
