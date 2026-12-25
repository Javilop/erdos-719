module

public import CycleTetra
import all PrivateDirections

/-! Strict separation even for induced tetrahedra, in every packing size m at least seven. The entire radius m−1 ball passes both tests. At distance m there is an all-empty maximum packing. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Cycle
open Finset Submission Full
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}

variable {i j k : Ix n} {a b : Bool} {v w : Vertex n} {t u r : Cell n} {M N : System n}
  {x y : Pick}


theorem passing (f : Ix n → Bool) (s : N ⊆ family n) (p : packing 4 N)
    (m : #N = #(options f)) (d : #(options f \ N) < n+7) :
    (∀ t ∈ N, ∃! u, replacement 4 (family n) N t u) ∧
      privateContacts (family n) N = privateContacts (family n) (options f) := by
  rcases classification s p (m.trans (chosen_count _)) with rfl | ⟨g,rfl⟩
  · rw [far] at d
    exact False.elim (Nat.lt_irrefl _ d)
  exact ⟨singleton g,(score_options g).trans (score_options f).symm⟩

theorem passes_six (f : Ix n → Bool) : radiusSix (family n) (options f) := by
  intro N s p m d
  have g := passing f s p m (by omega)
  exact ⟨g.1,g.2.le⟩

theorem local_cycle (n : ℕ) : localFamily (family n) :=
  ⟨fun _ h => family_size h,_,chosen_sub _,packed_options (fun _ => false),maximal _,
    passes_six (fun _ => false)⟩

theorem not_exact (n : ℕ) : ¬exactFamily (family n) := by
  intro h
  obtain ⟨p,l,_⟩ := h.2 (links n) (chosen_sub _) (packed_links n) (maximal _)
    _ (chosen_mem _ 0)
  exact no_private _ _ _ l

def face (i : Ix n) : Cell n := {(i,false),(i,true),(prev i,false)}

theorem exact_cost (n : ℕ) :
    ∃ C, coversByTriples (family n) C ∧ #C = n+7 ∧
      ∀ A, coversByTriples (family n) A → #C ≤ #A := by
  let C := (univ : Finset (Ix n)).image face
  have m : coversByTriples (family n) C := by
    constructor
    · intro t h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      simp [face,(cycle_distinct i).1.symm]
    intro t h
    obtain ⟨i,x,rfl⟩ := mem_family.mp h
    cases x with
    | none =>
      refine ⟨face (next i),mem_image_of_mem _ (mem_univ _),?_⟩
      simp [face,prev_next,insert_subset_iff,mem_link]
    | some b =>
      exact ⟨face i,mem_image_of_mem _ (mem_univ _),by simp [face,insert_subset_iff,mem_option]⟩
  have lower : ∀ A, coversByTriples (family n) A → n+7 ≤ #A := by
    intro A a
    have g : ∀ i : Ix n, ∃ t ∈ A, t ⊆ row i none := fun _ => a.2 _ (member _ _)
    choose f h k using g
    have b : #(univ : Finset (Ix n)) ≤ #A := by
      apply card_le_card_of_injOn f (fun i _ => h i)
      intro i _ j _ e
      exact (row_inj (no_common_three (packed_links n) (chosen_mem _ i) (chosen_mem _ j)
        (a.1 _ (h i)) (k i) (e.symm ▸ k j))).1
    simpa [Ix] using b
  have u : #C ≤ n+7 := card_image_le.trans (card_univ.trans (Fintype.card_fin _)).le
  exact ⟨C,m,Nat.le_antisymm u (lower C m),fun _ h => u.trans (lower _ h)⟩

/-- Both hypotheses still hold through all distances below the packing size.
The other maximum packing has no private replacement at any position. -/
theorem strict_separation (n : ℕ) :
    ∃ F : Finset (Finset (Fin (n+7) × Bool)),
      #F = (n+7) * 3 ∧ tetrahedra univ (shadow F) = F ∧ localFamily F ∧ ¬exactFamily F ∧
      (∃ C, coversByTriples F C ∧ #C = n+7 ∧ ∀ A, coversByTriples F A → #C ≤ #A) ∧
      ∃ M ⊆ F, packing 4 M ∧ #M = n+7 ∧ (∀ R ⊆ F, packing 4 R → #R ≤ #M) ∧
        (∀ N ⊆ F, packing 4 N → #N = #M → #(M \ N) < n+7 →
          (∀ t ∈ N, ∃! u, replacement 4 F N t u) ∧ privateContacts F N = privateContacts F M) ∧
        ∃ B ⊆ F, packing 4 B ∧ #B = #M ∧ #(M \ B) = n+7 ∧
          ∀ t ∈ B, ¬∃ u, replacement 4 F B t u := by
  let f := fun _ : Ix n => false
  refine ⟨family n,family_count n,induced n,local_cycle n,not_exact n,exact_cost n,
    options f,chosen_sub _,packed_options f,chosen_count _,maximal _,fun _ => passing f,
    links n,chosen_sub _,packed_links n,(chosen_count _).trans (chosen_count _).symm,
    far f,?_⟩
  rintro t _ ⟨u,h⟩
  exact no_private n t u h

end PrivateCover.Cycle
