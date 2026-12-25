module

public import ApexTest

/-! Hall assignments as partial functions and the unordered matching they realize. -/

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

variable {σ τ : α → α}

theorem select_hall (N : α → Row α) (h : ∀ X ⊆ I, #X ≤ #(X.biUnion N)) :
    ∃ σ : α → α, Set.InjOn σ ↑I ∧ ∀ x ∈ I, σ x ∈ N x := by
  let R : {x // x ∈ I} → Row α := fun v => N v.val
  have b : ∀ V, #V ≤ #((V : Finset {x // x ∈ I}).biUnion R) := by
    intro V
    have m : V.image Subtype.val ⊆ I := by
      intro _ a
      obtain ⟨x,_,rfl⟩ := mem_image.mp a
      exact x.property
    have p := h _ m
    rw [card_image_of_injective _ Subtype.val_injective,image_biUnion] at p
    exact p
  obtain ⟨f,s,d⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp b
  let σ : α → α := fun x => if v : x ∈ I then f ⟨x,v⟩ else x
  have a : ∀ x, ∀ v : x ∈ I, σ x = f ⟨x,v⟩ := fun _ v => dite_eq_left v
  refine ⟨σ,?_,fun x v => by rw [a x v];exact d _⟩
  intro x i y j e
  rw [a x i,a y j] at e
  exact congrArg Subtype.val (s e)

structure Chooses (G : Family α) (I : Row α) (σ : α → α) : Prop where
  inj : Set.InjOn σ ↑I
  edge : ∀ x ∈ I, Adj G x (σ x)
  clear : ∀ x ∈ I, σ x ∉ I

def pairsOf (I : Row α) (σ : α → α) := I.image (fun x => ({x,σ x} : Row α))

theorem mem_pairsOf : t ∈ pairsOf I σ ↔ ∃ x ∈ I, ({x,σ x} : Row α) = t := mem_image

theorem Chooses.sub (h : Chooses G I σ) : pairsOf I σ ⊆ G := by
  intro t m
  obtain ⟨x,i,rfl⟩ := mem_pairsOf.mp m
  exact (h.edge _ i).2

theorem Chooses.count (h : Chooses G I σ) : #(pairsOf I σ) = #I := by
  apply card_image_of_injOn
  intro x i y j e
  change ({x,σ x} : Row α) = {y,σ y} at e
  have k : x ∈ ({y,σ y} : Row α) := by rw [←e];exact mem_insert_self _ _
  rcases mem_insert.mp k with r | r
  · exact r
  exact False.elim (h.clear _ j ((mem_singleton.mp r) ▸ i))

theorem Chooses.match (h : Chooses G I σ) : Matching (pairsOf I σ) := by
  intro p m q l n
  obtain ⟨x,i,rfl⟩ := mem_pairsOf.mp m
  obtain ⟨y,j,rfl⟩ := mem_pairsOf.mp l
  have b : x ≠ y := fun e => n (e ▸ rfl)
  apply disjoint_left.mpr
  intro z a d
  simp only [mem_insert,mem_singleton] at a d
  rcases a with rfl | rfl <;> rcases d with d | d
  · exact b d
  · exact h.clear _ j (d ▸ i)
  · exact h.clear _ i (d.symm ▸ j)
  exact b (h.inj i j d)

theorem endpoints : ground (pairsOf I σ) = I ∪ I.image σ := by
  ext x
  constructor
  · intro l
    obtain ⟨p,m,k⟩ := mem_ground.mp l
    obtain ⟨y,i,rfl⟩ := mem_pairsOf.mp m
    rcases mem_insert.mp k with rfl | h
    · exact mem_union_left _ i
    exact mem_union_right _ (mem_image.mpr ⟨y,i,(mem_singleton.mp h).symm⟩)
  intro l
  rcases mem_union.mp l with i | i
  · exact in_ground (mem_pairsOf.mpr ⟨x,i,rfl⟩) (mem_insert_self _ _)
  obtain ⟨y,m,rfl⟩ := mem_image.mp i
  exact in_ground (mem_pairsOf.mpr ⟨y,m,rfl⟩)
    (mem_insert_of_mem (mem_singleton_self _))

end Representatives.Positions.Forests.ApexProof
