module

public import ApexExpansion

/-! A maximum matching and an equal vertex cover in any finite forest, with a specific injection from the cover to its complement. -/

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

def VertexCover (G : Family α) (C : Row α) := ∀ t ∈ G, Meet C t

omit [DecidableEq α] in
theorem VertexCover.bound (c : VertexCover G C) (h : J ⊆ G) (p : Matching J) : #J ≤ #C := by
  let f : {t // t ∈ J} → α := fun v => Classical.choose (c _ (h v.property))
  have a : ∀ v, f v ∈ C ∧ f v ∈ v.val :=
    fun v => Classical.choose_spec (c _ (h v.property))
  rw [←card_attach]
  exact card_le_card_of_injOn f (fun t _ => (a t).1)
    (fun t _ u _ e => Subtype.ext (p.equal t.property u.property (a t).2 (e.symm ▸ (a u).2)))

theorem VertexCover.independent (c : VertexCover G C) (V : Row α) : Independent G (V \ C) := by
  intro x i y j h
  obtain ⟨z,k,l⟩ := c _ h.2
  rcases mem_insert.mp l with rfl | m
  · exact (mem_sdiff.mp i).2 k
  exact (mem_sdiff.mp j).2 ((mem_singleton.mp m) ▸ k)

theorem Chooses.inside (p : Chooses G C σ) : C ⊆ ground G := fun _ h => (p.edge _ h).left

theorem Chooses.grow (p : Chooses D C σ) (m : D ⊆ G) (e : Adj G a x)
    (l : a ∉ ground D) (r : x ∉ ground D) :
    ∃ τ, Chooses G (insert a C) τ := by
  let τ := Function.update σ a x
  have n : ∀ v ∈ C, v ≠ a := by
    intro v i h
    exact l (h ▸ p.inside i)
  have f : ∀ v ∈ C, τ v = σ v := fun v i => Function.update_of_ne (n v i) _ _
  have g : τ a = x := Function.update_self _ _ _
  have b : ∀ v ∈ C, σ v ≠ x := fun v i h => r (h ▸ (p.edge v i).right)
  refine ⟨τ,?_,?_,?_⟩
  · intro v i w j h
    rcases mem_insert.mp i with rfl | y <;> rcases mem_insert.mp j with rfl | z
    · rfl
    · exact False.elim (b _ z ((f _ z).symm.trans (h.symm.trans g)))
    · exact False.elim (b _ y ((f _ y).symm.trans (h.trans g)))
    exact p.inj y z ((f _ y).symm.trans (h.trans (f _ z)))
  · intro v i
    rcases mem_insert.mp i with rfl | y
    · rw [g];exact e
    rw [f _ y]
    exact ⟨(p.edge _ y).1,m (p.edge _ y).2⟩
  intro v i j
  rcases mem_insert.mp i with rfl | y
  · rw [g] at j
    exact r (p.inside ((mem_insert.mp j).resolve_left e.1.symm))
  rw [f _ y] at j
  rcases mem_insert.mp j with z | z
  · exact l (z ▸ (p.edge _ y).right)
  exact p.clear _ y z

theorem konig (o : Forest D) : ∃ C, VertexCover D C ∧ ∃ σ, Chooses D C σ := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp [VertexCover],id,Set.injOn_id _,by simp,by simp⟩
    obtain ⟨x,i,a,n,k⟩ := o.leaf h
    obtain ⟨t,m,g⟩ := mem_ground.mp i
    obtain ⟨u,e,rfl⟩ := in_edge o.1 m g
    have l := (mem_insert.mp (k _ m g)).resolve_left n
    have eq := mem_singleton.mp l
    subst u
    let B := D.filter (fun t => a ∉ t)
    have b : B ⊆ D := filter_subset _ _
    have p : B ⊂ D := ssubset_iff_of_subset b |>.mpr
      ⟨_,m,fun v => (mem_filter.mp v).2 (k _ m g)⟩
    have d : a ∉ ground B := by
      intro q
      obtain ⟨_,y,z⟩ := mem_ground.mp q
      exact (mem_filter.mp y).2 z
    have f : x ∉ ground B := by
      intro q
      obtain ⟨_,y,z⟩ := mem_ground.mp q
      exact (mem_filter.mp y).2 (k _ (b y) z)
    obtain ⟨C,c,σ,r⟩ := ih B p (o.shrink b)
    refine ⟨insert a C,?_,r.grow b e.flip d f⟩
    intro t j
    by_cases v : a ∈ t
    · exact ⟨a,mem_insert_self _ _,v⟩
    exact (c _ (mem_filter.mpr ⟨j,v⟩)).more (subset_insert _ _)

end Representatives.Positions.Forests.ApexProof
