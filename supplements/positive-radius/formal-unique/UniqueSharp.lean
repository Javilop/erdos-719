module

public import UniqueAdditive
public import Mathlib.Data.Fintype.Prod
import all PrivateDirections

/-! The equality statement of Theorem 2 for arbitrary numbers of disjoint copies. The ground set has 7n points, the shadow 26n triples and the family 12n tetrahedra. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Equality
open Finset Submission
open scoped Classical
set_option autoImplicit false

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {F A B M H : Finset (Finset α)} {s t u v w p q : Finset α}
  {C N : Finset (Finset (β × α))} {r z : Finset (β × α)}
  {I : Finset β} {i j : β} {x : α} {l m n : ℕ}


def tight (F : Finset (Finset α)) (n : ℕ) : Prop :=
  exactFamily F ∧
  (∃ M ⊆ F, packing 4 M ∧ #M = n * 3) ∧
  (∀ N ⊆ F, packing 4 N → #N ≤ n * 3) ∧
  (∃ A, coversByTriples F A ∧ #A = n * 5) ∧
  (∀ B, coversByTriples F B → n * 5 ≤ #B)

theorem tight_copies (I : Finset β) (g : tight F 1) : tight (copies I F) #I := by
  obtain ⟨e,⟨M,s,p,b⟩,k,_,l⟩ := g
  have o : Optimum F M := ⟨s,p,fun N j x => (k _ j x).trans b.ge⟩
  have h := o.copies_max e.1 I
  have d : #(copies I M) = #I * 3 := by rw [o.tag_size e.1 I,b]
  have a : ∀ B, coversByTriples (copies I F) B → #I * 5 ≤ #B :=
    fun _ f => copies_lower (n := 5) l f
  have x := copies_exact I e
  refine ⟨x,⟨_,h.sub,h.pk,d⟩,fun _ i j => (h.maximum _ i j).trans d.le,?_,a⟩
  obtain ⟨C,y,z,r⟩ := four_unique x.1 h.sub h.pk h.maximum x.2
  rw [d] at z
  have m := a _ ⟨y,r⟩
  exact ⟨C,⟨y,r⟩,by omega⟩

theorem sharp_mixed_copies (n : ℕ) :
    tight (copies (univ : Finset (Fin n)) fourteen) n := by
  have h := tight_copies (univ : Finset (Fin n)) (F := fourteen) certified_mixed.extrema
  simpa using h

theorem sharp_induced_copies (n : ℕ) :
    ∃ F : Finset (Finset (Fin n × Fin 7)),
      #F = n * 12 ∧ #(shadow F) = n * 26 ∧
      tetrahedra univ (shadow F) = F ∧ tight F n := by
  let I := (univ : Finset (Fin n))
  refine ⟨copies I twelve,?_,?_,?_,?_⟩
  · rw [copies_count _ (fun _ => rows_live sharp_twelve.2.2.2.1.1),size_twelve]
    simp [I]
  · rw [copies_shadow,copies_count _ shadow_live,size_shadow]
    simp [I]
  · have h := copies_induced I sharp_twelve.2.2.2.1.1 rows_induced
    simpa [I] using h
  have h := tight_copies I (F := twelve) certified_induced.extrema
  simpa [I] using h

theorem arbitrarily_large (m : ℕ) :
    ∃ n ≥ m, ∃ F : Finset (Finset (Fin n × Fin 7)), tetrahedra univ (shadow F) = F ∧
    exactFamily F ∧ ∃ M ⊆ F, packing 4 M ∧ m ≤ #M ∧
      (∀ R ⊆ F, packing 4 R → #R ≤ #M) ∧
      ∃ C, coversByTriples F C ∧ (∀ A, coversByTriples F A → #C ≤ #A) ∧
      3 * #C = 5 * #M := by
  obtain ⟨F,_,_,h,x,⟨M,i,p,q⟩,l,⟨C,g,d⟩,s⟩ := sharp_induced_copies m
  exact ⟨m,le_rfl,F,h,x,M,i,p,by omega,fun _ a b => (l _ a b).trans q.ge,
    C,g,fun _ a => d.le.trans (s _ a),by omega⟩

end PrivateCover.Equality
