module

public import ApexSmall

/-! In an odd path the even indices, starting at index zero, are independent. Each can be left uncovered by a maximum matching. -/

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


theorem Line.expose (d : Line D V (2*k₀+1) v₀) (o : Sets 2 D) (u : i₀ ≤ k₀) :
    ∃ J, Batch D J k₀ ∧ v₀ (2*i₀) ∉ ground J := by
  have p := d.run_located (Subset.refl _) (s₀ := 0) (k₀ := i₀) (by omega)
  have q := d.run_located (Subset.refl _) (s₀ := 2*i₀+1) (k₀ := k₀-i₀) (by omega)
  have g : Disjoint (ground (run v₀ 0 i₀)) (ground (run v₀ (2*i₀+1) (k₀-i₀))) := by
    apply disjoint_left.mpr
    intro x m n
    obtain ⟨i,l,a,f⟩ := p.located _ m
    obtain ⟨j,r,b,h⟩ := q.located _ n
    have := d.inj i l j r (f.trans h.symm)
    omega
  have m := p.rows.merge q.rows o g
  rw [show i₀+(k₀-i₀) = k₀ by omega] at m
  refine ⟨_,m,?_⟩
  rw [ground_merge]
  intro f
  rcases mem_union.mp f with f | f
  · obtain ⟨i,l,a,r⟩ := p.located _ f
    have := d.inj i l (2*i₀) (by omega) r
    omega
  obtain ⟨i,l,a,r⟩ := q.located _ f
  have := d.inj i l (2*i₀) (by omega) r
  omega

theorem Line.independent_side (d : Line (induced G V) V (2*k₀+1) v₀)
    (o : Sets 2 G) :
    ∃ I ⊆ V, #I = k₀+1 ∧ Independent G I ∧
      ∀ x ∈ I, ∃ J, Batch (induced G V) J k₀ ∧ x ∉ ground J := by
  let I := (range (k₀+1)).image (fun i => v₀ (2*i))
  have sub : I ⊆ V := by
    intro x m
    obtain ⟨i,b,rfl⟩ := mem_image.mp m
    have := mem_range.mp b
    exact d.on _ (by omega)
  refine ⟨I,sub,?_,?_,?_⟩
  · apply (card_image_of_injOn ?_).trans (card_range _)
    intro i p j q e
    have := mem_range.mp p
    have := mem_range.mp q
    have := d.inj (2*i) (by omega) (2*j) (by omega) e
    omega
  · intro x p y q e
    obtain ⟨r,w,b⟩ := d.consecutive (e.restrict (sub p) (sub q)).2
    obtain ⟨i,f,rfl⟩ := mem_image.mp p
    obtain ⟨j,g,rfl⟩ := mem_image.mp q
    have := mem_range.mp f
    have := mem_range.mp g
    rcases pair_ident.mp b with ⟨a,c⟩ | ⟨a,c⟩
    · have := d.inj r (by omega) (2*i) (by omega) a
      have := d.inj (r+1) w (2*j) (by omega) c
      omega
    have := d.inj r (by omega) (2*j) (by omega) a
    have := d.inj (r+1) w (2*i) (by omega) c
    omega
  intro x p
  obtain ⟨i,b,rfl⟩ := mem_image.mp p
  exact d.expose (edge_sets o (induced_sub _ _)) (Nat.le_of_lt_succ (mem_range.mp b))

end Representatives.Positions.Forests.ApexProof
