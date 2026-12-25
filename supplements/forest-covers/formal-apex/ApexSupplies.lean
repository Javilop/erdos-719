module

public import ApexEndpoint

/-! Local offers excluding a shared terminal edge. The first path has two choices for the spoke it supplies. -/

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


theorem Long.give_start (h : Long G a b i j k l w) :
    Offer G {{a,i},{j,k},{l,w}} {a,i} {i,j} {k,a,b} 3 := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  refine ⟨Batch.three h.ai h.jk h.lw ⟨aj,ak,ij,ik⟩ ⟨al,aw,il,iw⟩ ⟨jl,jw,kl,kw⟩,
    by simp,card_le_three,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair]

theorem Long.give_next (h : Long G a b i j k l w) :
    Offer G {{b,i},{a,j},{l,w}} {a,j} {i,j} {k,a,b} 3 := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  refine ⟨Batch.three h.bi h.aj h.lw ⟨ab.symm,bj,ai.symm,ij⟩ ⟨bl,bw,il,iw⟩ ⟨al,aw,jl,jw⟩,
    by simp,card_le_three,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair]

theorem Short.take_start (h : Short G a b i j k) :
    Offer G {{i,j},{a,k}} {i,j} {a,i} {j,b} 2 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.ij h.ak ⟨ai.symm,ik,aj.symm,jk⟩,
    by simp,card_le_two,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair]

theorem Long.take_start (h : Long G a b i j k l w) :
    Offer G {{i,j},{b,l},{a,w}} {i,j} {a,i} {j,l,b} 3 := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  refine ⟨Batch.three h.ij h.bl h.aw ⟨bi.symm,il,bj.symm,jl⟩ ⟨ai.symm,iw,aj.symm,jw⟩ ⟨ab.symm,bw,al.symm,lw⟩,
    by simp,card_le_three,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair]

theorem Long.take_inner (h : Long G a b i j k l w) :
    Offer G {{b,i},{j,k},{a,w}} {j,k} {a,j} {i,l,b} 3 := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  refine ⟨Batch.three h.bi h.jk h.aw ⟨bj,bk,ij,ik⟩ ⟨ab.symm,bw,ai.symm,iw⟩ ⟨aj.symm,jw,ak.symm,kw⟩,
    by simp,card_le_three,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair]

end Representatives.Positions.Forests.ApexProof
