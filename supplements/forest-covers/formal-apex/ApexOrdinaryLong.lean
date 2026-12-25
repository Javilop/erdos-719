module

public import ApexOrdinary

/-! The two terminal pairs at a long leaf are always available. -/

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

variable {σ : α → α} {P₀ : Row α} {δ : α → Entry α}

theorem Long.inner_next (h : Long G a y i j k l w) : ({j,k} : Row α) ∈ inside G a y := by
  obtain ⟨_,_,aj,ak,_,_,_,yj,yk,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h.order
  exact inside_iff.mpr ⟨h.jk.2,by simp [aj,ak],by simp [yj,yk]⟩

theorem Long.grants (h : Long (star F x) a y i j k l w) :
    ({{i,j},{j,k},{k,l},{l,w}} : Family α) ⊆ grants F a y c x ∅ :=
  insert_subset (inside_grant h.inner_edge)
    (insert_subset (inside_grant h.inner_next)
      (insert_subset (inside_grant (flip_mem h.reverse.inner_next))
        (singleton_subset_iff.mpr (inside_grant (flip_mem h.reverse.inner_edge)))))

theorem Stage.terminal_safe (s : Stage F a y c X Z H σ J R)
    (h : Long (star F x) a y i j k l w) :
    Safe (regular X a c J R) y {i,j} := by
  apply Safe.single (inside_iff.mp h.inner_edge).2.2
  exact fun m => h.swap.extra s.hub.hard (mem_point_link.mp (s.official m)).2

theorem Stage.long_unused (s : Stage F a y c X Z H σ J R) (v : x ∈ Z) :
    x ∉ usedAt X (selected a c J R) :=
  fun i => (mem_sdiff.mp (s.routes.chosen (s.represented i))).2 v

theorem Stage.ordinary_long (s : Stage F a y c X Z H σ J R) (v : x ∈ Z) (u : x ∉ P₀) :
    Issued F a y c X Z H σ J R P₀ x := by
  obtain ⟨i,j,l,w,h⟩ := s.routes.long _ v
  have g : Safe (regular X a c J R) y {l,w} := by
    rw [pair_comm];exact s.terminal_safe h.reverse
  have r : Tagged F a y X Z H σ (J ∪ R) P₀ x {l,w} := by
    rw [pair_comm];exact Tagged.long h.reverse
  apply Issued.of_spot h.basic h.grants (Free.two (s.terminal_safe h) g)
    (by decide) (tags_two (Tagged.long h) r) Returnable.none (disjoint_empty_right _)
  rw [baseCost,unit_no (s.long_unused v),unit_no u,unit_yes v,card_empty]
  omega

end Representatives.Positions.Forests.ApexProof
