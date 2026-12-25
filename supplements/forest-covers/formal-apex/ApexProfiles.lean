module

public import ApexNarrow

/-! The remaining spokes in the two allowed path profiles. -/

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


theorem Strip.force_inner (h : Strip G a b 5 v₀) : Adj G b (v₀ 1) := by
  by_contra miss
  have p := h.run_located (s₀ := 1) (k₀ := 1) (by omega)
  have w := p.double h (i₀ := 0) (j₀ := 4) (by omega) (by omega) (by omega)
    (by omega) (by omega) (h.odd_first (k₀ := 2) le_rfl) (h.swap.odd_last (k₀ := 2) le_rfl)
  let C : Row α := {a,v₀ 0,v₀ 3}
  have t : v₀ 0 ∈ C := by simp [C]
  have r : v₀ 3 ∈ C := by simp [C]
  apply h.test (C := C) w (by omega) (by exact card_le_three)
    (fun _ => .left (mem_insert_self _ _)) (fun _ _ _ => .left (mem_insert_self _ _))
  · intro i d e
    have l : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases l with rfl | rfl | rfl | rfl | rfl
    · exact .right t
    · exact False.elim (miss e)
    · exact False.elim (h.swap.odd_block (k₀ := 2) (by omega) (by omega) rfl e)
    · exact .right r
    exact .edge (mem_insert_self _ _)
  intro i d
  have l : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases l with rfl | rfl | rfl | rfl
  · exact .left t
  · exact .edge (mem_insert_of_mem (mem_insert_of_mem
      (run_in _ (i₀ := 1) (by omega) (by omega) (by omega))))
  · exact .right r
  exact .left r

theorem Strip.short_start (h : Strip G a b 3 v₀) : Adj G a (v₀ 0) := by
  have g : ¬Adj G (v₀ 0) (v₀ 2) := by
    intro e
    have := h.edge_indices (by decide : 0 < 3) (by decide : 2 < 3) e
    omega
  have i : v₀ 0 ∈ ground G := (h.step (i₀ := 0) (by decide)).left
  have j : v₀ 2 ∈ ground G := (h.step (i₀ := 1) (by decide)).right
  exact (h.graph.five h.size i j h.first (h.path.distinct (by decide) (by decide) (by decide))
    (h.avoid (by decide : 0 < 3)).1 (h.avoid (by decide : 2 < 3)).1 g).flip

theorem Strip.short_mid (h : Strip G a b 3 v₀) :
    Adj G a (v₀ 1) ∨ (Adj G a b ∧ Adj G b (v₀ 1)) := by
  by_cases e : Adj G a (v₀ 1)
  · exact .inl e
  have i : v₀ 1 ∈ ground G := (h.step (i₀ := 1) (by decide)).left
  have j := h.avoid (by decide : 1 < 3)
  exact .inr ⟨h.graph.five h.size h.first i h.second j.1.symm h.diff j.2 e,
    (h.graph.five h.size i h.first h.second j.1 j.2 h.diff (fun d => e d.flip)).flip⟩

end Representatives.Positions.Forests.ApexProof
