module

public import PositionMarks

/-! Theorem 1. It is enough to check expansion on subfamilies with at most one private point in each row. -/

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

def ReducedExpansion (A : Family α) :=
  ∀ B ⊆ A, Reduced B → 5 * #B ≤ 2 * #(ground B)

theorem reduced_good (o : Uniform A) (d : ReducedExpansion A) : Good A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases q : Reduced A
    · obtain ⟨l,r⟩ := q.tight o (d _ (Subset.refl _) q)
      exact selected_good o q l r
    unfold Reduced at q
    push Not at q
    obtain ⟨t,m,k⟩ := q
    have r : ReducedExpansion (A.erase t) :=
      fun B u h => d _ (u.trans (erase_subset _ _)) h
    exact (ih _ (erase_ssubset m) (o.shrink (erase_subset _ _)) r).add k m

theorem expansion_marks (o : Uniform A) (d : Expands A) :
    ∃ mark, Marks A mark ∧ NoRecip A mark :=
  reduced_good o (fun _ m _ => d _ m)

theorem Good.outcome (e : Good A) (p : Input F A J) : FullOutcome F (#A + #J) := by
  obtain ⟨_,m,h⟩ := e
  have v := p.attach.use_marks m h
  rwa [p.count] at v

theorem expanded_alternative (p : Input F A J) (d : Expands A) : FullOutcome F (#A + #J) :=
  Good.outcome (expansion_marks (input_uniform p) d) p

theorem expanded_bound (p : Input F A J) (d : Expands A) (m : #A + #J = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F :=
  (expanded_alternative p d).bound m

theorem reduced_bound (p : Input F A J) (d : ReducedExpansion A)
    (m : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  ((reduced_good (input_uniform p) d).outcome p).bound m

theorem expanded_decomposition (h : C ⊆ W.powersetCard 3)
    (p : Input (tetrahedra W C) A J) (d : Expands A)
    (m : #A + #J = packingNumber (tetrahedra W C)) : Decomposes W C :=
  from_cover h (expanded_bound p d m)

end Representatives.Positions
