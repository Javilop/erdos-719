module

public import ApexBonus

/-! Reduce to multiple short leaves. If possible forbid a leaf outside H. The tight count then forces H to be empty. -/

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

theorem Routes.forbid_leaf (r : Routes F a y c X Z H σ) (m : z ∈ X) (v : z ∉ H) :
    ∃ J R, Stage F a y c X Z H σ J R ∧ z ∈ missed X H (J ∪ R) := by
  have n : z ∉ extended (star F y) a c X H :=
    fun k => (mem_union.mp k).elim (ordinary_missing _ _ _ m) v
  obtain ⟨J,R,u,f⟩ := r.extend n
  exact ⟨J,R,⟨r,u⟩,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,v⟩,f⟩⟩

theorem Routes.choose (r : Routes F a y c X Z H σ) :
    ∃ J R, Stage F a y c X Z H σ J R ∧
      1 ≤ #H + #(missed X H (J ∪ R)) ∧ (X ⊆ H ∨ H = ∅) := by
  by_cases k : X ⊆ H
  · obtain ⟨J,R,u,_⟩ := r.extend r.exceptional.1
    have := card_pos.mpr (r.hub.some.mono k)
    exact ⟨J,R,⟨r,u⟩,by omega,.inl k⟩
  obtain ⟨z,m,v⟩ := not_subset.mp k
  obtain ⟨J,R,s,f⟩ := r.forbid_leaf m v
  have := card_pos.mpr (show (missed X H (J ∪ R)).Nonempty from ⟨_,f⟩)
  have := s.basic_score.1
  exact ⟨J,R,s,by omega,.inr (card_eq_zero.mp (by omega))⟩

theorem Routes.through_c (r : Routes F a y c X Z H σ) (n : Z = ∅)
    (w : c ∈ ground (reserve F a y c X)) :
    ∃ x ∈ X, ∃ i j k, Short (star F x) a y i j k ∧ (c = i ∨ c = j ∨ c = k) := by
  obtain ⟨t,m,v⟩ := mem_ground.mp w
  have f := (mem_union.mp m).resolve_left (fun q => (mem_main.mp q).2.2.1 v)
  obtain ⟨x,u,l⟩ := mem_biUnion.mp f
  obtain ⟨i,k,s⟩ := r.short _ u (by simp [n])
  have g := s.points (in_ground (inside_iff.mp l).1 v)
  exact ⟨x,u,_,_,_,s,((g.resolve_left r.hub.places.2.1.symm).resolve_left r.hub.places.2.2.symm)⟩

theorem Hub.another_leaf (h : Hub F a y c X) (m : x ∈ X)
    (u : Short (star F x) a y i j k) (v : c = i ∨ c = j ∨ c = k) :
    ∃ z ∈ X, z ≠ x := by
  apply exists_mem_ne _ _
  by_contra f
  have w : X = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
    (by rw [card_singleton];omega)).symm
  subst X
  have := h.single_short u
  grind only

theorem Routes.remaining (r : Routes F a y c X Z H σ) :
    H = ∅ ∧ Z = ∅ ∧ ∃ x ∈ X, ∃ i j k, Short (star F x) a y i j k ∧
      (c = i ∨ c = j ∨ c = k) := by
  obtain ⟨J,R,s,d,v⟩ := r.choose
  have f := s.basic_score.2 d
  have n := v.elim r.small (fun u => s.no_longs u d)
  have g := r.through_c n f.at_c
  refine ⟨?_,n,g⟩
  apply v.resolve_left
  intro l
  obtain ⟨x,m,_,_,_,u,w⟩ := g
  obtain ⟨z,p,q⟩ := r.hub.another_leaf m u w
  exact q (card_le_one.mp (show #H ≤ 1 from by have := f.missed_at_most;omega) _ (l p) _ (l m))

end Representatives.Positions.Forests.ApexProof
