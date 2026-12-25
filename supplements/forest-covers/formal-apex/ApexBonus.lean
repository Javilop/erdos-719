module

public import ApexMatched

/-! A long path in the tight case gives an extra unit. Its middle is absent and lies on no short path. -/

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

theorem Routes.missing_off_short (r : Routes F a y c X Z H σ) (u : H = ∅)
    (m : z ∈ X) (v : z ∉ Z) (n : Absent (star F y) c i) (j : i ∈ t) :
    t ∉ inside (star F z) a y := by
  intro b
  obtain ⟨p,q,s⟩ := inside_iff.mp b
  obtain ⟨_,_,h⟩ := r.short _ m v
  have g : a ≠ i := fun e => q (e ▸ j)
  have f : y ≠ i := fun e => s (e ▸ j)
  rcases h.spoke_or_center (in_ground p j) g f with w | w
  · exact n.1 (w.shift r.hub.hard.size).right
  subst i
  have l := r.meets _ m v n
  simp [u] at l

theorem Stage.gain_long (s : Stage F a y c X Z H σ J R)
    (h : Long (star F x) a y i j (σ x) l w) (u : H = ∅)
    (v : x ∈ Z) (n : Absent (star F y) c (σ x))
    (p : ({a,w} : Row α) ∉ regular X a c J R) :
    Issued F a y c X Z H σ J R {x} x := by
  have q : ({σ x,l} : Row α) ∈ inside (star F x) a y := flip_mem h.reverse.inner_next
  have t : Tagged F a y X Z H σ (J ∪ R) {x} x {σ x,l} :=
    .inl ⟨q,.inr (.inr ⟨mem_singleton_self _,fun _ m e =>
      s.routes.missing_off_short u m e n (mem_insert_self _ _)⟩)⟩
  have f := Safe.single (inside_iff.mp q).2.2 (not_in_left (away_mono n.1 s.official))
  have g : y ∉ ({a,w} : Row α) := by simp [h.order.1.symm,h.bw.1]
  apply Issued.of_spot h.bonus h.grants
    (Free.three (s.terminal_safe h) f (Safe.single g p)) (by decide)
    (tags_three (Tagged.long h) t (Tagged.apex h.reverse.begins))
    Returnable.none (disjoint_empty_right _)
  rw [baseCost,unit_yes v,unit_yes (mem_singleton_self x),unit_no (s.long_unused v),card_empty]
  omega

theorem Stage.no_longs (s : Stage F a y c X Z H σ J R) (u : H = ∅)
    (v : 1 ≤ #H + #(missed X H (J ∪ R))) : Z = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x m
  have n := (s.basic_score.2 v).long_absent _ m
  obtain ⟨i,j,l,w,h⟩ := s.routes.long _ m
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,iw,_,_,_,_,_,_⟩ := h.order
  have r := s.matching.shrink (clear_sub X _)
  apply s.bonus (s.routes.longs m) v
  rcases r.alternative (a := a) iw with g | g
  · exact s.gain_long h.reverse u m n g
  exact s.gain_long h u m n g

end Representatives.Positions.Forests.ApexProof
