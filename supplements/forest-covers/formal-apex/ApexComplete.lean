module

public import ApexFrame

/-! Separate the internal matching from its extension to outside points. This form will be used twice. -/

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

structure Extension (G : Family α) (V : Row α) (J R : Family α) : Prop where
  inside : J ⊆ induced G V
  extra : R ⊆ G
  across : ∀ t ∈ R, ∃ x ∈ V, ∃ y, y ∉ V ∧ t = {x,y}
  matching : Matching (J ∪ R)
  balance : 2 * #J + #R = #V
  maximum : ∀ M ⊆ induced G V, Matching M → #M ≤ #J

theorem Chooses.restrict (h : Chooses G I σ) (m : X ⊆ I) : Chooses G X σ :=
  ⟨fun _ i _ j => h.inj (m i) (m j),fun _ i => h.edge _ (m i),
    fun _ i n => h.clear _ (m i) (m n)⟩

theorem pairsOf_mono (m : X ⊆ I) (σ : α → α) : pairsOf X σ ⊆ pairsOf I σ :=
  image_subset_image m

theorem complete_matching (o : Expands G) (a : V ⊆ ground G) (d : Forest (induced G V))
    (n : z ∉ V) : ∃ J R, Extension G V J R ∧ z ∉ ground (J ∪ R) := by
  obtain ⟨C,σ,h,e⟩ := o.frame a d n
  let I := V \ C
  let K := inbox V C σ
  have b : K ⊆ I := filter_subset _ _
  have f := h.chosen.restrict b
  have k := h.chosen.restrict (show I \ K ⊆ V \ C from sdiff_subset)
  have l : pairsOf K σ ∪ pairsOf (I \ K) σ = pairsOf I σ := by
    unfold pairsOf
    rw [←image_union,union_sdiff_of_subset b]
  refine ⟨pairsOf K σ,pairsOf (I \ K) σ,⟨?_,k.sub,?_,by rw [l];exact h.chosen.match,?_,?_⟩,?_⟩
  · intro t m
    refine mem_induced.mpr ⟨f.sub m,?_⟩
    obtain ⟨x,i,rfl⟩ := mem_pairsOf.mp m
    exact insert_subset (mem_sdiff.mp (b i)).1 (singleton_subset_iff.mpr (mem_filter.mp i).2)
  · intro t m
    obtain ⟨x,i,rfl⟩ := mem_pairsOf.mp m
    obtain ⟨j,r⟩ := mem_sdiff.mp i
    exact ⟨x,(mem_sdiff.mp j).1,σ x,fun v => r (mem_filter.mpr ⟨j,v⟩),rfl⟩
  · rw [f.count,k.count]
    have q : #K = #C := h.count
    have r := card_sdiff_add_card_eq_card b
    have p : #I + #C = #V := card_sdiff_add_card_eq_card h.sub
    omega
  · intro M m p
    rw [f.count]
    exact (h.cover.bound m p).trans h.count.symm.le
  rw [l,endpoints]
  intro q
  rcases mem_union.mp q with r | r
  · exact n (mem_sdiff.mp r).1
  obtain ⟨x,i,w⟩ := mem_image.mp r
  exact e x i w

theorem Extension.both (h : Extension G V J R) : J ∪ R ⊆ G :=
  union_subset (h.inside.trans (induced_sub _ _)) h.extra

theorem Extension.left (h : Extension G V J R) : Matching J :=
  h.matching.shrink subset_union_left

theorem Extension.right (h : Extension G V J R) : Matching R :=
  h.matching.shrink subset_union_right

theorem Extension.bound (h : Extension G V J R) (a : ground G ⊆ V ∪ X)
    (b : z ∉ ground (J ∪ R)) : #R ≤ #(X.erase z) := by
  have m : VertexCover R (X.erase z) := by
    intro t i
    obtain ⟨x,_,y,n,rfl⟩ := h.across _ i
    have r : y ∈ ({x,y} : Row α) := mem_insert_of_mem (mem_singleton_self _)
    have k := in_ground (h.extra i) r
    have f : y ≠ z := fun e => b (e ▸ in_ground (mem_union_right J i) r)
    exact ⟨y,mem_erase.mpr ⟨f,(mem_union.mp (a k)).resolve_left n⟩,r⟩
  exact m.bound (Subset.refl _) h.right

end Representatives.Positions.Forests.ApexProof
