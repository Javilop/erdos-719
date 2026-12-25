module

public import CycleContacts
import all PrivateDirections

/-! Any packing has at most one row at each position. In a packing of maximum size a single connector forces the full cycle of connectors. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Cycle
open Finset Submission Full
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}

variable {i j k : Ix n} {a b : Bool} {v w : Vertex n} {t u r : Cell n} {M N : System n}
  {x y : Pick}


theorem unique_position (p : packing 4 M) (h : row i x ∈ M) (g : row i y ∈ M) :
    x = y := by
  by_contra ng
  exact disjoint_tests (same_pos i x y) (p _ h _ g (fun q => ng (row_inj q).2))

theorem selection (s : M ⊆ family n) (p : packing 4 M) :
    ∃ f : Ix n → Pick, M ⊆ chosen f := by
  have g : ∀ i : Ix n, ∃ x, ∀ y, row i y ∈ M → y = x := by
    intro i
    by_cases h : ∃ x, row i x ∈ M
    · obtain ⟨x,e⟩ := h
      exact ⟨x,fun _ j => unique_position p j e⟩
    exact ⟨none,fun _ j => False.elim (h ⟨_,j⟩)⟩
  choose f h using g
  refine ⟨f,fun t a => ?_⟩
  obtain ⟨i,x,rfl⟩ := mem_family.mp (s a)
  exact mem_chosen.mpr ⟨i,by rw [h _ _ a]⟩

theorem upper (s : M ⊆ family n) (p : packing 4 M) : #M ≤ n+7 := by
  obtain ⟨f,h⟩ := selection s p
  exact (card_le_card h).trans (chosen_count f).le

theorem chosen_mem (f : Ix n → Pick) (i : Ix n) : row i (f i) ∈ chosen f :=
  mem_chosen.mpr ⟨i,rfl⟩

theorem in_chosen {f : Ix n → Pick} : row i x ∈ chosen f ↔ f i = x := by
  constructor
  · intro h
    obtain ⟨j,e⟩ := mem_chosen.mp h
    obtain ⟨rfl,k⟩ := row_inj e
    exact k
  intro e
  rw [←e]
  exact chosen_mem _ _

def options (f : Ix n → Bool) := chosen (fun i => some (f i))

def links (n : ℕ) := chosen (fun _ : Ix n => none)

theorem packed {f : Ix n → Pick} (h : ∀ i j, f i = none → f j = none) :
    packing 4 (chosen f) := by
  intro t a u b q
  obtain ⟨i,rfl⟩ := mem_chosen.mp a
  obtain ⟨j,rfl⟩ := mem_chosen.mp b
  apply not_touch.mp
  intro r
  rcases contacts.mp r with e | ⟨e,m,_⟩ | ⟨e,m,_⟩
  · exact q (by rw [e])
  · exact m (h i j e)
  exact m (h j i e)

theorem packed_options (f : Ix n → Bool) : packing 4 (options f) :=
  packed fun _ _ e => False.elim (by cases e)

theorem packed_links (n : ℕ) : packing 4 (links n) := packed fun _ _ _ => rfl

theorem maximal (f : Ix n → Pick) :
    ∀ R ⊆ family n, packing 4 R → #R ≤ #(chosen f) := by
  intro R s p
  rw [chosen_count]
  exact upper s p

theorem propagation {f : Ix n → Pick} (p : packing 4 (chosen f))
    (i : Ix n) (a : f i = none) : f (next i) = none := by
  by_contra ng
  have d := (cycle_distinct i).2.1
  have h : Touch 4 (row i (f i)) (row (next i) (f (next i))) :=
    contacts.mpr (.inr (.inl ⟨a,ng,rfl⟩))
  exact disjoint_tests h (p _ (chosen_mem _ _) _ (chosen_mem _ _) (fun e => d (row_inj e).1.symm))

theorem classification (s : M ⊆ family n) (p : packing 4 M) (m : #M = n+7) :
    M = links n ∨ ∃ f : Ix n → Bool, M = options f := by
  obtain ⟨f,h⟩ := selection s p
  have e := eq_of_subset_of_card_le h ((chosen_count _).trans m.symm).le
  rw [e] at p ⊢
  by_cases a : ∃ i, f i = none
  · obtain ⟨i,x⟩ := a
    have d := cycle_invariant (fun j => f j = none) (propagation p) i x
    exact .inl (congrArg chosen (funext d))
  have b : ∀ i, ∃ y : Bool, f i = some y := by
    intro i
    cases t : f i with
    | none => exact False.elim (a ⟨_,t⟩)
    | some y => exact ⟨y,rfl⟩
  choose z r using b
  exact .inr ⟨z,congrArg chosen (funext r)⟩

theorem apart (f : Ix n → Bool) : Disjoint (options f) (links n) := by
  apply disjoint_left.mpr
  intro t i j
  obtain ⟨k,rfl⟩ := mem_chosen.mp i
  cases in_chosen.mp j

theorem far (f : Ix n → Bool) : #(options f \ links n) = n+7 := by
  rw [sdiff_eq_self_of_disjoint (apart f)]
  exact chosen_count _

end PrivateCover.Cycle
