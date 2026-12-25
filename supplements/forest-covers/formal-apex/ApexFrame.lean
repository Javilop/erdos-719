module

public import ApexRepair

/-! The matching observation. In the induced forest prescribe a minimum cover and use every point off the cover, with one forbidden outside point. -/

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

structure Frame (G : Family α) (V C : Row α) (σ : α → α) : Prop where
  sub : C ⊆ V
  cover : VertexCover (induced G V) C
  chosen : Chooses G (V \ C) σ
  all : C ⊆ (V \ C).image σ

theorem independent_induced (p : VertexCover (induced G V) C) : Independent G (V \ C) := by
  intro x i y j h
  exact p.independent V _ i _ j (h.restrict (mem_sdiff.mp i).1 (mem_sdiff.mp j).1)

theorem Expands.choose_avoiding (o : Expands G) (a : I ⊆ ground G) (b : Independent G I)
    (z : α) : ∃ σ, Chooses G I σ ∧ ∀ x ∈ I, σ x ≠ z := by
  let N := fun x => (near G x).erase z
  have p : ∀ X ⊆ I, #X ≤ #(X.biUnion N) := by
    intro X i
    by_cases h : X.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp h]
    have m : neighbours G X ⊆ insert z (X.biUnion N) := by
      intro y l
      obtain ⟨x,j,k⟩ := mem_neighbours.mp l
      by_cases e : y = z
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨x,j,mem_erase.mpr ⟨e,mem_near.mpr k⟩⟩)
    have d := (card_le_card m).trans (card_insert_le _ _)
    have t := o X (i.trans a) h (b.shrink i)
    omega
  obtain ⟨σ,l,k⟩ := select_hall N p
  have q : ∀ x ∈ I, Adj G x (σ x) := fun x m => mem_near.mp (mem_erase.mp (k x m)).2
  exact ⟨σ,⟨l,q,fun x m n => b x m _ n (q x m)⟩,fun x m => (mem_erase.mp (k x m)).1⟩

theorem Expands.frame (o : Expands G) (a : V ⊆ ground G) (d : Forest (induced G V))
    (n : z ∉ V) : ∃ C σ, Frame G V C σ ∧ ∀ x ∈ V \ C, σ x ≠ z := by
  obtain ⟨C,p,τ,k⟩ := konig d
  have b := k.inside.trans (induced_ground G V)
  obtain ⟨σ,s,h⟩ := o.choose_avoiding (sdiff_subset.trans a) (independent_induced p) z
  have r : ∀ c ∈ C, τ c ∈ V \ C := fun c i =>
    mem_sdiff.mpr ⟨induced_ground G V (k.edge c i).right,k.clear c i⟩
  let R : α → α → Prop := fun x y => Adj G x y ∧ y ∉ V \ C ∧ y ≠ z
  have w : ∀ x ∈ V \ C, R x (σ x) :=
    fun x i => ⟨s.edge _ i,s.clear _ i,h _ i⟩
  have q : ∀ y ∈ C, R (τ y) y := by
    intro y i
    have e := (k.edge y i).flip
    exact ⟨⟨e.1,(mem_induced.mp e.2).1⟩,fun m => (mem_sdiff.mp m).2 i,fun m => n (m ▸ b i)⟩
  have f := repair_allowed s.inj r w q
  exact ⟨C,_,⟨b,p,⟨repair_injective s.inj r,fun x i => (f x i).1,fun x i => (f x i).2.1⟩,
    repair_contains s.inj k.inj r⟩,fun x i => (f x i).2.2⟩

def inbox (V C : Row α) (σ : α → α) := (V \ C).filter (fun x => σ x ∈ V)

theorem Frame.exact (h : Frame G V C σ) : (inbox V C σ).image σ = C := by
  ext x
  constructor
  · intro l
    obtain ⟨y,i,rfl⟩ := mem_image.mp l
    obtain ⟨m,n⟩ := mem_filter.mp i
    exact by_contra fun a => h.chosen.clear _ m (mem_sdiff.mpr ⟨n,a⟩)
  intro l
  obtain ⟨y,i,rfl⟩ := mem_image.mp (h.all l)
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨i,h.sub l⟩,rfl⟩

theorem Frame.count (h : Frame G V C σ) : #(inbox V C σ) = #C := by
  have a : Set.InjOn σ ↑(inbox V C σ) := fun _ m _ n =>
    h.chosen.inj (mem_filter.mp m).1 (mem_filter.mp n).1
  exact (card_image_of_injOn a).symm.trans (congrArg card h.exact)

end Representatives.Positions.Forests.ApexProof
