module

public import ApexShapes

/-! Lemma 3. Converting the length and spoke bounds to exact link descriptions. -/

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

variable {v₀ : ℕ → α} {i₀ j₀ k₀ l₀ : ℕ}


theorem Strip.short (h : Strip G a b 3 v₀) : Short G a b (v₀ 0) (v₀ 1) (v₀ 2) := by
  refine ⟨?_,h.short_start,h.swap.short_start,h.reverse.short_start,h.swap.reverse.short_start,
    h.step (i₀ := 0) (by decide),h.step (i₀ := 1) (by decide),h.short_mid,h.swap.short_mid,?_⟩
  · exact ⟨h.diff,
      (h.avoid (by decide : 0 < 3)).1.symm,
      (h.avoid (by decide : 1 < 3)).1.symm,
      (h.avoid (by decide : 2 < 3)).1.symm,
      (h.avoid (by decide : 0 < 3)).2.symm,
      (h.avoid (by decide : 1 < 3)).2.symm,
      (h.avoid (by decide : 2 < 3)).2.symm,
      h.path.distinct (by decide : 0 < 3) (by decide : 1 < 3) (by decide),
      h.path.distinct (by decide : 0 < 3) (by decide : 2 < 3) (by decide),
      h.path.distinct (by decide : 1 < 3) (by decide : 2 < 3) (by decide)⟩
  apply h.edges
  · intro _;simp
  · intro i d _
    have l : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases l with rfl | rfl | rfl <;> simp
  · intro i d _
    have l : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases l with rfl | rfl | rfl <;> simp
  intro i d
  have l : i = 0 ∨ i = 1 := by omega
  rcases l with rfl | rfl <;> simp

theorem Strip.long (h : Strip G a b 5 v₀) :
    Long G a b (v₀ 0) (v₀ 1) (v₀ 2) (v₀ 3) (v₀ 4) := by
  refine ⟨?_,h.odd_first (k₀ := 2) le_rfl,h.swap.odd_first (k₀ := 2) le_rfl,
    h.swap.force_inner,h.force_inner,h.swap.reverse.force_inner,h.reverse.force_inner,
    h.odd_last (k₀ := 2) le_rfl,h.swap.odd_last (k₀ := 2) le_rfl,
    h.step (i₀ := 0) (by decide),h.step (i₀ := 1) (by decide),
    h.step (i₀ := 2) (by decide),h.step (i₀ := 3) (by decide),?_⟩
  · exact ⟨h.diff,
      (h.avoid (by decide : 0 < 5)).1.symm,
      (h.avoid (by decide : 1 < 5)).1.symm,
      (h.avoid (by decide : 2 < 5)).1.symm,
      (h.avoid (by decide : 3 < 5)).1.symm,
      (h.avoid (by decide : 4 < 5)).1.symm,
      (h.avoid (by decide : 0 < 5)).2.symm,
      (h.avoid (by decide : 1 < 5)).2.symm,
      (h.avoid (by decide : 2 < 5)).2.symm,
      (h.avoid (by decide : 3 < 5)).2.symm,
      (h.avoid (by decide : 4 < 5)).2.symm,
      h.path.distinct (by decide : 0 < 5) (by decide : 1 < 5) (by decide),
      h.path.distinct (by decide : 0 < 5) (by decide : 2 < 5) (by decide),
      h.path.distinct (by decide : 0 < 5) (by decide : 3 < 5) (by decide),
      h.path.distinct (by decide : 0 < 5) (by decide : 4 < 5) (by decide),
      h.path.distinct (by decide : 1 < 5) (by decide : 2 < 5) (by decide),
      h.path.distinct (by decide : 1 < 5) (by decide : 3 < 5) (by decide),
      h.path.distinct (by decide : 1 < 5) (by decide : 4 < 5) (by decide),
      h.path.distinct (by decide : 2 < 5) (by decide : 3 < 5) (by decide),
      h.path.distinct (by decide : 2 < 5) (by decide : 4 < 5) (by decide),
      h.path.distinct (by decide : 3 < 5) (by decide : 4 < 5) (by decide)⟩
  apply h.edges
  · exact fun e => False.elim (h.odd_apart (k₀ := 2) le_rfl e)
  · intro i d e
    have l : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases l with rfl | rfl | rfl | rfl | rfl <;> try simp
    exact False.elim (h.odd_block (k₀ := 2) (i₀ := 2) (by decide) (by decide) rfl e)
  · intro i d e
    have l : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases l with rfl | rfl | rfl | rfl | rfl <;> try simp
    exact False.elim (h.swap.odd_block (k₀ := 2) (i₀ := 2) (by decide) (by decide) rfl e)
  intro i d
  have l : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases l with rfl | rfl | rfl | rfl <;> simp

theorem Rigid.forms (h : Rigid G) (d : Forest (induced G (rest G a b))) :
    (∃ i j k, Short G a b i j k) ∨ ∃ i j k l w, Long G a b i j k l w := by
  obtain ⟨n,v,r⟩ := h.path d
  rcases r.length with rfl | rfl
  · exact .inl ⟨_,_,_,r.short⟩
  exact .inr ⟨_,_,_,_,_,r.long⟩

end Representatives.Positions.Forests.ApexProof
