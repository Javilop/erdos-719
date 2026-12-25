module

public import ApexRelease

/-! A matched marked leaf uses its two released payments, with one additional unit if its match goes to the apex. -/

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

theorem Stage.matched (s : Stage F a y c X Z H σ J R)
    (u : x ∈ usedAt X (selected a c J R)) (n : x ∉ P₀) :
    Issued F a y c X Z H σ J R P₀ x := by
  have v := s.represented u
  have m := s.routes.sub v
  have q := (mem_sdiff.mp (s.routes.chosen v)).2
  obtain ⟨i,k,r,e⟩ := s.award u
  have t := (s.routes.absent _ v).1
  have d : ¬Adj (star F x) y (σ x) := fun j => t (j.shift s.hub.hard.size).right
  obtain ⟨ay,aj⟩ := r.hidden_both d
  have g : σ x ∉ ground (regular X a c J R) := away_mono t s.official
  have f := (r.absent_out t).mono_left s.external_sub
  have z := s.routes.release v
  have b : baseCost X Z P₀ a c J R x = 3 := by
    rw [baseCost,unit_no q,unit_no n,unit_yes u]
  rcases e with e | e
  · have j := s.mixed_free m (selected_sub a c J R e)
    have l : y ≠ σ x := r.order.2.2.2.2.2.1
    apply Issued.of_spot (r.hidden aj d)
      (singleton_subset_iff.mpr (mem_union_left _ (mem_insert_self _ _)))
      (Free.two (Safe.mixed j) (Safe.single (by simp [ay.1.symm,l]) (not_in_right g)))
      (by decide)
      (tags_two (Tagged.mixed (selected_sub a c J R e)) (Tagged.hidden v)) z f
    rw [r.inner_count,b]
    omega
  have j := s.mixed_free m (selected_sub a c J R e)
  have l : Tagged F a y X Z H σ (J ∪ R) P₀ x {a,y} := by
    rw [pair_comm];exact Tagged.mixed (selected_sub a c J R e)
  apply Issued.of_spot (r.at_apex ay) (empty_subset _)
    (Free.two (Safe.reversed j) (Safe.single (inside_iff.mp r.inner_edge).2.2 (not_in_right g)))
    (by decide) (tags_two l (Tagged.short r q)) z f
  rw [b,r.inner_count,s.apex_credit m e]

theorem Stage.standard (s : Stage F a y c X Z H σ J R) (m : x ∈ X) (n : x ∉ P₀) :
    Issued F a y c X Z H σ J R P₀ x := by
  by_cases v : x ∈ Z
  · exact s.ordinary_long v n
  by_cases u : x ∈ usedAt X (selected a c J R)
  · exact s.matched u n
  exact s.unmatched_short m v u n

theorem Stage.basic_score (s : Stage F a y c X Z H σ J R) :
    #H + #(missed X H (J ∪ R)) ≤ 1 ∧
      (1 ≤ #H + #(missed X H (J ∪ R)) → Tight F a y c X Z H σ J R) := by
  have v := s.limit (empty_subset _) (by simp) (fun _ m => s.standard m (notMem_empty _))
  rwa [card_empty,Nat.add_zero] at v

theorem Stage.bonus (s : Stage F a y c X Z H σ J R) (m : x ∈ X)
    (u : 1 ≤ #H + #(missed X H (J ∪ R)))
    (p : Issued F a y c X Z H σ J R {x} x) : False := by
  apply s.improved m u
  intro z n
  by_cases e : z = x
  · subst z;exact p
  exact s.standard n (fun v => e (mem_singleton.mp v))

end Representatives.Positions.Forests.ApexProof
