module

public import PositionHall

/-! The finite Hall criterion on an ordinary finset, and its minimal obstructions. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
variable {γ : Type*} [DecidableEq γ] {N : α → Finset γ}
  {X Y Z R B D : Finset α} {x y z : α} {v : γ}

def Enough (N : α → Finset γ) (X : Finset α) :=
  ∀ Y ⊆ X, #Y ≤ #(Y.biUnion N)

def Small (N : α → Finset γ) (Y : Finset α) :=
  #(Y.biUnion N) < #Y

def Critical (N : α → Finset γ) (Y : Finset α) :=
  Small N Y ∧ ∀ Z ⊂ Y, #Z ≤ #(Z.biUnion N)

theorem enough_iff [Inhabited γ] :
    Enough N X ↔ ∃ f : α → γ, Set.InjOn f ↑X ∧ ∀ x ∈ X, f x ∈ N x := by
  constructor
  · intro h
    have d : ∀ s : Finset {x // x ∈ X}, #s ≤ #(s.biUnion fun i => N i.val) := by
      intro s
      have k := h (s.image Subtype.val) (by
        intro x m
        obtain ⟨i,_,rfl⟩ := mem_image.mp m
        exact i.property)
      rw [card_image_of_injective _ Subtype.val_injective] at k
      refine k.trans (card_le_card ?_)
      intro y p
      obtain ⟨x,m,q⟩ := mem_biUnion.mp p
      obtain ⟨i,l,rfl⟩ := mem_image.mp m
      exact mem_biUnion.mpr ⟨i,l,q⟩
    obtain ⟨g,i,p⟩ := (all_card_le_biUnion_card_iff_existsInjective'
      (fun a : {x // x ∈ X} => N a.val)).mp d
    refine ⟨fun x => if m : x ∈ X then g ⟨x,m⟩ else default,?_,?_⟩
    · intro x a y b e
      change x ∈ X at a
      change y ∈ X at b
      simp only [dite_eq_left a,dite_eq_left b] at e
      exact congrArg Subtype.val (i e)
    intro x m
    simp only [dite_eq_left m]
    exact p ⟨_,m⟩
  rintro ⟨f,i,p⟩ Y m
  exact card_le_card_of_injOn f (fun x a => mem_biUnion.mpr ⟨x,a,p _ (m a)⟩)
    (fun _ a _ b e => i (m a) (m b) e)

omit [DecidableEq α] in
theorem Small.critical (h : Small N X) : ∃ Y ⊆ X, Critical N Y := by
  let L := X.powerset.filter (Small N)
  have f : L.Nonempty := ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨Y,a,b⟩ := exists_minimal f
  obtain ⟨s,t⟩ := mem_filter.mp a
  refine ⟨Y,mem_powerset.mp s,t,?_⟩
  intro Z c
  by_contra! ng
  exact c.2 (b (mem_filter.mpr ⟨mem_powerset.mpr (c.1.trans (mem_powerset.mp s)),ng⟩) c.1)

omit [DecidableEq α] in
theorem Critical.some (h : Critical N X) : X.Nonempty :=
  card_pos.mp ((Nat.zero_le _).trans_lt h.1)

theorem Critical.size (h : Critical N X) : #(X.biUnion N) + 1 = #X := by
  obtain ⟨x,m⟩ := h.some
  have a := (h.2 _ (erase_ssubset m)).trans
    (card_le_card (biUnion_subset_biUnion_of_subset_left N (erase_subset x X)))
  have b := card_erase_add_one m
  have d := h.1
  unfold Small at d
  omega

theorem Critical.twice (h : Critical N X) (m : x ∈ X) (a : v ∈ N x) :
    ∃ y ∈ X, y ≠ x ∧ v ∈ N y := by
  have eq : (X.erase x).biUnion N = X.biUnion N := by
    refine eq_of_subset_of_card_le (biUnion_subset_biUnion_of_subset_left N (erase_subset _ _)) ?_
    have d := card_erase_add_one m
    have e := h.size
    exact (show #(X.biUnion N) ≤ #(X.erase x) by omega).trans (h.2 _ (erase_ssubset m))
  have b := show v ∈ X.biUnion N from mem_biUnion.mpr ⟨x,m,a⟩
  rw [←eq] at b
  obtain ⟨y,c,d⟩ := mem_biUnion.mp b
  exact ⟨_,(mem_erase.mp c).2,(mem_erase.mp c).1,d⟩

end Representatives.Positions
