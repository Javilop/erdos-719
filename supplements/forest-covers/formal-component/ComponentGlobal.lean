module

public import ComponentVicinity

/-! An arbitrary packing with good components gives a global gain or cover. It need not initially be maximal. -/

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

theorem vicinity_nested (F : Family α) (m : B ⊆ A) :
    vicinity (vicinity F A) B = vicinity F B := by
  ext t
  simp only [mem_vicinity]
  exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,u,b,c⟩ => ⟨⟨a,u,m b,c⟩,u,b,c⟩⟩

theorem merge_component (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (b : B ⊆ A) (a : ClosedRows A B)
    (x : FullOutcome (vicinity F B) #B)
    (y : FullOutcome (vicinity F (A \ B)) #(A \ B)) : FullOutcome F #A := by
  rcases x with ⟨_,i,j,k⟩ | ⟨C,c,d⟩
  · exact a.lift o m l b i j k
  rcases y with ⟨_,i,j,k⟩ | ⟨D,e,f⟩
  · exact a.compl.lift o m l sdiff_subset i j k
  by_cases q : F ⊆ vicinity F A
  swap
  · obtain ⟨_,g,h⟩ := not_subset.mp q
    exact outside_gain o m l g h
  refine .inr ⟨C ∪ D,⟨c.1.union e.1,?_⟩,?_⟩
  · intro t h
    have z := q h
    rw [←vicinity_union F b] at z
    rcases mem_union.mp z with r | r
    · exact (c.2 _ r).mono subset_union_left
    exact (e.2 _ r).mono subset_union_right
  have g := card_sdiff_add_card_eq_card b
  exact (card_union_le _ _).trans (by omega)

theorem by_components (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (p : ∀ B, Component A B → FullOutcome (vicinity F B) #B) : FullOutcome F #A := by
  induction A using Finset.strongInductionOn generalizing F with
  | _ A ih =>
    by_cases q : A.Nonempty
    swap
    · by_cases s : F.Nonempty
      · obtain ⟨_,a⟩ := s
        exact outside_gain o m l a (fun z =>
          let ⟨_,t,h,_⟩ := mem_vicinity.mp z
          q ⟨t,h⟩)
      exact .inr ⟨∅,⟨by simp [Faces],fun t h => False.elim (s ⟨t,h⟩)⟩,by simp⟩
    obtain ⟨B,h⟩ := component_some q
    apply merge_component o m l h.subset h.closed (p _ h)
    have r : A \ B ⊂ A := by
      obtain ⟨t,a⟩ := h.some
      exact (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨t,h.subset a,fun y => (mem_sdiff.mp y).2 a⟩
    refine ih _ r (fun _ z => o _ (vicinity_sub _ _ z)) (vicinity_extends o (r.1.trans m))
      (fun _ i _ j => l _ (r.1 i) _ (r.1 j)) ?_
    intro Y g
    rw [vicinity_nested F g.subset]
    exact p Y ⟨g.subset.trans r.1,g.some,g.connected,h.closed.compl.chain g.closed g.subset⟩

theorem component_alternative (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (d : ComponentSize A) : FullOutcome F #A := by
  apply by_components o m l
  intro B h
  exact hall_alternative (fun _ a => o _ (vicinity_sub _ _ a)) (vicinity_extends o (h.subset.trans m))
    (fun _ i _ j => l _ (h.subset i) _ (h.subset j))
    (component_hall (fun _ i => o _ (m i)) d h)

theorem component_bound (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (d : ComponentSize A) (n : #A = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F :=
  (component_alternative o m l d).bound n

theorem component_decomposition (h : C ⊆ W.powersetCard 3)
    (m : A ⊆ tetrahedra W C) (l : Packing A)
    (d : ComponentSize A) (n : #A = packingNumber (tetrahedra W C)) :
    Decomposes W C :=
  from_cover h (component_bound (fun _ i => (mem_tetra.mp i).2.1) m l d n)

end Representatives.Positions
