module

public import ApexHall

/-! A deficient independent set gives a matching reduction. Minimize the number of neighbours plus the number of deleted vertices. -/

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


theorem critical_set (s : X.Nonempty) (d : #(neighbours G X) ≤ #X) :
    ∃ Y ⊆ X, Y.Nonempty ∧ #(neighbours G Y) ≤ #Y ∧
      ∀ Z ⊆ Y, #(neighbours G Y) ≤ #(neighbours G Z) + #(Y \ Z) := by
  let L := X.powerset.filter Finset.Nonempty
  have a : X ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),s⟩
  let f : Row α → ℕ := fun Y => #(neighbours G Y) + #(X \ Y)
  let P : ℕ → Prop := fun n => ∃ Y ∈ L, f Y = n
  have n : ∃ t, P t := ⟨_,X,a,rfl⟩
  obtain ⟨Y,b,e⟩ := Nat.find_spec n
  have k : ∀ Z ∈ L, f Y ≤ f Z := by
    intro Z j
    rw [e]
    exact Nat.find_min' n ⟨_,j,rfl⟩
  obtain ⟨i,m⟩ := mem_filter.mp b
  have r := mem_powerset.mp i
  have q := k X a
  dsimp [f] at q
  rw [show X \ X = ∅ from sdiff_self,card_empty] at q
  have p := card_sdiff_add_card_eq_card r
  refine ⟨Y,r,m,by omega,?_⟩
  intro Z l
  by_cases n : Z.Nonempty
  · have c := k Z (mem_filter.mpr ⟨mem_powerset.mpr (l.trans r),n⟩)
    dsimp [f] at c
    have := card_sdiff_add_card_eq_card (l.trans r)
    have := card_sdiff_add_card_eq_card l
    omega
  rw [not_nonempty_iff_eq_empty.mp n,sdiff_empty]
  omega

theorem critical_hall (b : ∀ Z ⊆ Y, #(neighbours G Y) ≤ #(neighbours G Z) + #(Y \ Z)) :
    ∀ S ⊆ neighbours G Y, #S ≤ #(S.biUnion fun v => near G v ∩ Y) := by
  intro S i
  let Q := S.biUnion fun v => near G v ∩ Y
  have a : neighbours G (Y \ Q) ⊆ neighbours G Y \ S := by
    intro x h
    obtain ⟨y,r,e⟩ := mem_neighbours.mp h
    obtain ⟨l,d⟩ := mem_sdiff.mp r
    exact mem_sdiff.mpr ⟨mem_neighbours.mpr ⟨y,l,e⟩,fun m =>
      d (mem_biUnion.mpr ⟨x,m,mem_inter.mpr ⟨mem_near.mpr e.flip,l⟩⟩)⟩
  have j := card_le_card a
  have k := card_sdiff_add_card_eq_card i
  have w := b (Y \ Q) sdiff_subset
  have p : Y \ (Y \ Q) ⊆ Q := by
    intro v h
    obtain ⟨l,r⟩ := mem_sdiff.mp h
    exact by_contra fun n => r (mem_sdiff.mpr ⟨l,n⟩)
  have := card_le_card p
  change #S ≤ #Q
  omega

theorem Rigid.expands (o : Rigid G) : Expands G := by
  intro X i s q
  by_contra! ng
  obtain ⟨Y,a,b,_,v⟩ := critical_set s ng
  obtain ⟨σ,l,p⟩ := select_hall _ (critical_hall v)
  have c : Chooses G (neighbours G Y) σ :=
    ⟨l,fun _ m => mem_near.mp (mem_inter.mp (p _ m)).1,
      fun _ m => disjoint_left.mp (q.shrink a).away (mem_inter.mp (p _ m)).2⟩
  obtain ⟨x,h⟩ := b
  obtain ⟨t,d,k⟩ := mem_ground.mp (i (a h))
  obtain ⟨y,e,_⟩ := in_edge o.size d k
  have u : (neighbours G Y).Nonempty := ⟨y,mem_neighbours.mpr ⟨x,h,e⟩⟩
  apply o.stuck
  refine ⟨_,c.sub,u.image _,c.match,neighbours G Y,c.count.symm.le,?_⟩
  rintro t m _ ⟨z,r,g⟩
  rw [endpoints] at r
  rcases mem_union.mp r with j | j
  · exact ⟨_,j,g⟩
  obtain ⟨w,n,rfl⟩ := mem_image.mp j
  obtain ⟨v,e,rfl⟩ := in_edge o.size m g
  exact ⟨v,mem_neighbours.mpr ⟨_,(mem_inter.mp (p _ n)).2,e⟩,mem_insert_of_mem (mem_singleton_self _)⟩

end Representatives.Positions.Forests.ApexProof
