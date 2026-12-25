module

public import ComponentDecrease

/-! Strict local improvements preserve the marks and stop after at most the initial number of double rows. -/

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


inductive Switches (F : Family α) (P : Parts α) : Parts α → Parts α → ℕ → Prop where
  | stop (S : Parts α) : Switches F P S S 0
  | more {S I J : Parts α} {n : ℕ} : Shorter F S P I → Switches F P I J n → Switches F P S J (n+1)

theorem Switches.cost (h : Switches F P S I n) :
    n + #(both F I P) ≤ #(both F S P) ∧ #I = #S ∧ I.image Prod.fst = S.image Prod.fst := by
  induction h with
  | stop => exact ⟨le_of_eq (zero_add _),rfl,rfl⟩
  | more d _ ih =>
    obtain ⟨_,_,c,e,k⟩ := d.data
    exact ⟨by omega, ih.2.1.trans c, ih.2.2.trans e⟩

theorem stop_reachable (o : Product F S P) (s : Shield F S P) :
    ∃ I n, Switches F P S I n ∧ Product F I P ∧ Shield F I P ∧ SparseDoubles F I P := by
  suffices v : ∀ q : ℕ, ∀ I, Product F I P → Shield F I P → #(both F I P) ≤ q →
      ∃ J n, Switches F P I J n ∧ Product F J P ∧ Shield F J P ∧ SparseDoubles F J P by
    exact v _ _ o s le_rfl
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro I e a b
    by_cases h : SparseDoubles F I P
    · exact ⟨I,0,.stop _,e,a,h⟩
    unfold SparseDoubles at h
    push Not at h
    obtain ⟨K,d⟩ := h
    obtain ⟨p,z,_,_,l⟩ := d.data
    obtain ⟨J,n,r,c,f,g⟩ := ih _ (lt_of_lt_of_le l b) _ p z le_rfl
    exact ⟨J,n+1,.more d r,c,f,g⟩

theorem sparse_choice (o : Product F S P) (h : Shield F S P) :
    ∃ I, Product F I P ∧ Shield F I P ∧ #I = #S ∧ SparseDoubles F I P := by
  obtain ⟨I,_,m,p,q,k⟩ := stop_reachable o h
  exact ⟨I,p,q,m.cost.2.1,k⟩

end Representatives.Positions
