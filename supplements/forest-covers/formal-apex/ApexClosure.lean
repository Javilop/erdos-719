module

public import ApexRestore

/-! The only outstanding deficit is one. Forbidding another leaf gives the recovered match and closes Theorem 1. -/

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

theorem Stage.restore (s : Stage F a y c X Z H σ J R)
    (p : Tight F a y c X Z H σ J R) (u : H = ∅) (v : Z = ∅) (m : x ∈ X)
    (h : Short (star F x) a y i j k) (d : c = i ∨ c = j ∨ c = k)
    (g : x ∈ ground (J ∪ R)) : Issued F a y c X Z H σ J R {x} x := by
  have n : x ∉ extended (star F y) a c X H := fun q =>
    (mem_union.mp q).elim (ordinary_missing _ _ _ m) (fun f => notMem_empty _ (u ▸ f))
  obtain ⟨z,l,w⟩ := s.extension.partner n g
  have za : z ≠ a := fun e => s.routes.exceptional.1 (e ▸ l)
  have zc : z ≠ c := fun e => s.routes.exceptional.2 (e ▸ l)
  have zy : z ≠ y := fun e => point_link_away F y (e ▸ s.routes.active l)
  have e : Adj (star F y) x z := ⟨w.1,s.extension.extra w.2⟩
  have b := e.shift s.hub.hard.size
  have f := mem_union_right J w.2
  rcases ((h.points b.right).resolve_left za).resolve_left zy with rfl | rfl | rfl
  · exact s.restore_end p u v m h (d.resolve_left zc.symm) f
  · rcases d with d | d | d
    · subst i;exact s.restore_middle p u v m h b f
    · exact False.elim (zc d.symm)
    subst k;exact s.restore_middle p u v m h.reverse b f
  exact s.restore_end p u v m h.reverse (by grind only) f

theorem Routes.finish (r : Routes F a y c X Z H σ) : False := by
  obtain ⟨u,v,x,m,i,j,k,h,d⟩ := r.remaining
  obtain ⟨z,l,w⟩ := r.hub.another_leaf m h d
  obtain ⟨J,R,s,f⟩ := r.forbid_leaf l (by simp [u])
  have b : 1 ≤ #H + #(missed X H (J ∪ R)) := by
    have := card_pos.mpr (show (missed X H (J ∪ R)).Nonempty from ⟨_,f⟩)
    omega
  have p := s.basic_score.2 b
  have g : x ∈ ground (J ∪ R) := by
    by_contra n
    have q : x ∈ missed X H (J ∪ R) := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,by simp [u]⟩,n⟩
    exact w (card_le_one.mp (show #(missed X H (J ∪ R)) ≤ 1 from
      by have := p.missed_at_most;omega) _ f _ q)
  exact s.bonus m b (s.restore p u v m h d g)

theorem Hub.impossible (h : Hub F a y c X) : False := by
  obtain ⟨_,_,_,r⟩ := h.routes
  exact r.finish

theorem Hard.no_apex (h : Hard F) : ¬Apex F := by
  intro v
  obtain ⟨_,_,p⟩ := h.seed v
  obtain ⟨_,_,_,r⟩ := p.hub
  exact r.impossible

theorem triple_principle (α : Type*) [DecidableEq α] : TriplePrinciple α := by
  intro F o n h
  by_contra v
  exact (show Hard F from ⟨o,n,v⟩).no_apex h

end Representatives.Positions.Forests.ApexProof
