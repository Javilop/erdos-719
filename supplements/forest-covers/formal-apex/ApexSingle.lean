module

public import ApexSwitch

/-! Completion of the last case in the direct argument. A single short path cannot pass through c. -/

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


theorem Hub.endpoint_case (h : Hub F a y c {x}) (s : Short (star F x) a y c j k) : False := by
  obtain ⟨J,R,p,e⟩ := h.extend (ordinary_missing _ _ _ (mem_singleton_self _))
  have g : 2 < #(ordinary (star F y) a c {x}) := by
    by_contra v
    exact h.small_ordinary s p e (le_of_not_gt v)
  by_cases u : c ∈ ground (J ∪ R)
  swap
  · exact h.large_free_c s p e u g
  obtain ⟨i,_,r⟩ := p.partner (ordinary_next _ _ _ _) u
  have t := card_pos.mpr (show R.Nonempty from ⟨_,r.2⟩)
  have := (h.endpoint_line s p e).2
  obtain ⟨_,_,p',e',w⟩ := h.change_outer s p e (by omega)
  exact h.large_free_c s p' e' w g

theorem Hub.single_short (h : Hub F a y c {x}) (s : Short (star F x) a y i j k) :
    c ≠ i ∧ c ≠ j ∧ c ≠ k :=
  ⟨fun n => h.endpoint_case (n.symm ▸ s),fun n => h.middle_case (n.symm ▸ s),
    fun n => h.endpoint_case (n.symm ▸ s.reverse)⟩

end Representatives.Positions.Forests.ApexProof
