module

public import ForestFour

/-! Lemma 7. A simultaneous division of the four-position lists and one pair per three-position list exists exactly at strict weighted expansion. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

namespace Forests

variable {ι β γ : Type*} [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
  {X Y Z : Finset ι} {r₀ : ι → Row β} {π : β → α} {ρ : α → γ} {i₀ j₀ : ι}
  {f₀ : ι → Family β} {s₀ t₀ u₀ v₀ : Row β} {x₀ y₀ z₀ w₀ : β}

omit [DecidableEq β] [DecidableEq ι] in
theorem tight_or_loose (s : Spacious r₀ π X) :
    (∃ Y ⊂ X, Y.Nonempty ∧ Tight r₀ π Y) ∨ Loose r₀ π X := by
  by_cases a : ∃ Y ⊂ X, Y.Nonempty ∧ Tight r₀ π Y
  · exact .inl a
  right
  intro Y m l
  have b := s Y m.1 l
  have v : ¬Tight r₀ π Y := fun h => a ⟨Y,m,l,h⟩
  unfold Tight at v
  unfold need at v ⊢
  omega

theorem feasible (d : Counts r₀ X) (s : Spacious r₀ π X) : Feasible r₀ π X := by
  induction X using Finset.strongInductionOn generalizing π with
  | _ X ih =>
    by_cases q : X.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp q]
      exact ⟨fun _ => ∅,by simp [Select,batch,Acyclic]⟩
    rcases tight_or_loose s with ⟨Y,m,l,p⟩ | h
    · have a := ih Y m (d.shrink m.1) (s.shrink m.1)
      obtain ⟨i,k⟩ := l
      have u : X \ Y ⊂ X := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨i,m.1 k,fun y => (mem_sdiff.mp y).2 k⟩
      obtain ⟨z,w⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (s Y m.1 ⟨i,k⟩))
      exact recombine a (ih _ u (d.shrink u.1) (p.remaining m.1 s w)) m.1
    by_cases c : ∃ i ∈ X, #(r₀ i) = 3
    · obtain ⟨i,m,k⟩ := c
      have a := s.one m
      rw [demand,ite_eq_right (by omega : #(r₀ i) ≠ 4)] at a
      obtain ⟨t,l,r,e⟩ := choose_pair a
      obtain ⟨z,w⟩ := card_pos.mp (by omega : 0 < #(t.image π))
      exact attach_three m k l r e
        (ih _ (erase_ssubset m) (d.shrink (erase_subset _ _)) (h.remaining m w e))
    have four : ∀ i ∈ X, #(r₀ i) = 4 := fun i m =>
      (d i m).resolve_left fun b => c ⟨_,m,b⟩
    obtain ⟨i,m,x,a,u⟩ := solitary s four q
    obtain ⟨t,v,w,l,r,e,k⟩ := four_pairs (four i m) m s a u
    obtain ⟨z,b⟩ := card_pos.mp (by omega : 0 < #(t.image π))
    exact attach_four m l u w r e k
      (ih _ (erase_ssubset m) (d.shrink (erase_subset _ _)) (h.remaining m b e))

theorem list_criterion (d : Counts r₀ X) : Feasible r₀ π X ↔ Spacious r₀ π X :=
  ⟨fun ⟨_,s⟩ => s.spacious,feasible d⟩

end Forests

end Representatives.Positions
