module

public import ApexEven

/-! Odd paths. Splitting the path before an interior vertex forces the two kinds of missing edges in Section 5. -/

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

theorem end_edges_cut (h : Strip G a b (2*k₀+1) v₀) (p : Batch G J m)
    (b : k₀+1 ≤ m) (q : ({v₀ 0,v₀ 1} : Row α) ∈ J)
    (e : ({v₀ (2*k₀-1),v₀ (2*k₀-1+1)} : Row α) ∈ J) : False := by
  have large := h.large
  have size := alternate_size v₀ 2 (k₀-1)
  apply h.pay_pair (C := alternate v₀ 2 (k₀-1)) p (by omega)
  intro i t
  by_cases r : i = 0
  · subst i;exact .edge q
  by_cases v : i = 2*k₀-1
  · subst i;exact .edge e
  by_cases d : i % 2 = 0
  · exact .left (alternate_in _ (by omega) (by omega) (by omega))
  exact .right (alternate_in _ (by omega) (by omega) (by omega))

theorem Strip.expose (h : Strip G a b (2*k₀+1) v₀) (a : 0 < i₀) (b : i₀ < k₀) :
    ∃ J, Located G v₀ (2*k₀+1) J k₀ (fun i => i ≠ 2*i₀) ∧
      ({v₀ 0,v₀ 1} : Row α) ∈ J ∧ ({v₀ (2*k₀-1),v₀ (2*k₀-1+1)} : Row α) ∈ J := by
  have p := h.run_located (s₀ := 0) (k₀ := i₀) (by omega)
  have q := h.run_located (s₀ := 2*i₀+1) (k₀ := k₀-i₀) (by omega)
  have r := p.join h q (by intros;omega)
  rw [show i₀+(k₀-i₀) = k₀ by omega] at r
  refine ⟨_,⟨r.rows,?_⟩,mem_union_left _ (run_in v₀ (i₀ := 0) (by omega) (by omega) (by omega)),
    mem_union_right _ (run_in v₀ (by omega) (by omega) (by omega))⟩
  intro x m
  obtain ⟨i,l,d,e⟩ := r.located _ m
  exact ⟨_,l,by omega,e⟩

theorem Strip.odd_apart (h : Strip G a b (2*k₀+1) v₀) (q : 2 ≤ k₀) : ¬Adj G a b := by
  intro e
  obtain ⟨J,c,p,f⟩ := h.expose (i₀ := 1) (by omega) (by omega)
  exact end_edges_cut h (c.both h e) le_rfl (mem_insert_of_mem p) (mem_insert_of_mem f)

theorem Strip.odd_block (h : Strip G a b (2*k₀+1) v₀) (u : 0 < i₀) (v : i₀ < 2*k₀)
    (s : i₀ % 2 = 0) : ¬Adj G a (v₀ i₀) := by
  intro e
  obtain ⟨J,c,p,f⟩ := h.expose (i₀ := i₀/2) (by omega) (by omega)
  have k := c.single h (i₀ := i₀) (by omega) (by omega) e
  exact end_edges_cut h k le_rfl (mem_insert_of_mem p) (mem_insert_of_mem f)

end Representatives.Positions.Forests.ApexProof
