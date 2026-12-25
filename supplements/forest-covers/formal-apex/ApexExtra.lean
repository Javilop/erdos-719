module

public import ApexOne

/-! Extra restriction in Section 5. A row using a terminal pair and an exceptional point would pay for a four-row reduction. -/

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


theorem Adj.avoid_left (h : Adj (link F {x}) a b) : x ≠ a :=
  fun e => point_link_away F x (e ▸ h.left)

theorem Adj.avoid_right (h : Adj (link F {x}) a b) : x ≠ b :=
  h.flip.avoid_left

theorem meet_pair : Meet C {a,b} ↔ a ∈ C ∨ b ∈ C := by
  constructor
  · rintro ⟨x,m,n⟩
    rcases mem_insert.mp n with rfl | s
    · exact .inl m
    exact .inr ((mem_singleton.mp s) ▸ m)
  rintro (m|m)
  · exact ⟨_,m,mem_insert_self _ _⟩
  exact ⟨_,m,mem_insert_of_mem (mem_singleton_self _)⟩

theorem Long.extra (h : Long (link F {x}) a b i j k l w) (o : Hard F) :
    ({a,i,j} : Row α) ∉ F := by
  intro u
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  have e : x ∉ ({a,i,j} : Row α) := by
    simp [h.ai.avoid_left,h.ai.avoid_right,h.aj.avoid_right]
  have p := Batch.three h.bi h.jk h.aw ⟨bj,bk,ij,ik⟩ ⟨ab.symm,bw,ai.symm,iw⟩
    ⟨aj.symm,jw,ak.symm,kw⟩
  apply o.plus_one (C := {l,b}) u e p _ card_le_two
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair,insert_subset_iff]
  intro t m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl | rfl <;>
    simp [insert_subset_iff,ab.symm,bi,bj,ak.symm,ik.symm,jk.symm,aw.symm,iw.symm,jw.symm]

end Representatives.Positions.Forests.ApexProof
