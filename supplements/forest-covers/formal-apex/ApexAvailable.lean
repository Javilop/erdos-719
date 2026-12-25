module

public import ApexRoutes

/-! Count all vertices available to the reserve forest. Equality forces c to occur and every long middle to be absent. -/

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

variable {σ : α → α}

theorem Long.inner_edge (h : Long G a b i j k l w) : ({i,j} : Row α) ∈ inside G a b := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  exact inside_iff.mpr ⟨h.ij.2,by simp [ai,aj],by simp [bi,bj]⟩

theorem Hub.reserve_some (h : Hub F a y c X) : (reserve F a y c X).Nonempty := by
  obtain ⟨x,m⟩ := h.some
  obtain ⟨i,p⟩ := h.shapes _ m
  rcases p with ⟨_,_,u⟩ | ⟨_,_,_,_,u⟩ <;> exact ⟨_,h.has_path m u.inner_edge⟩

theorem Short.spoke_or_center (h : Short G a b i j k) (v : z ∈ ground G)
    (u : a ≠ z) (n : b ≠ z) : Adj G b z ∨ z = j := by
  rcases ((h.points v).resolve_left u.symm).resolve_left n.symm with rfl | rfl | rfl
  · exact .inl h.bi
  · exact .inr rfl
  exact .inl h.bk

theorem Long.spoke_or_center (h : Long G a b i j k l w) (v : z ∈ ground G)
    (u : a ≠ z) (n : b ≠ z) : Adj G b z ∨ z = k := by
  rcases ((h.points v).resolve_left u.symm).resolve_left n.symm with rfl | rfl | rfl | rfl | rfl
  · exact .inl h.bi
  · exact .inl h.bj
  · exact .inr rfl
  · exact .inl h.bl
  exact .inl h.bw

def unseen (G : Family α) (c : α) (Z : Row α) (σ : α → α) :=
  Z.filter (fun x => Absent G c (σ x))

def available (G : Family α) (a c : α) (X Z H : Row α) (σ : α → α) :=
  ordinary G a c X ∪ H.image σ ∪ (unseen G c Z σ).image σ

theorem Routes.available_at (r : Routes F a y c X Z H σ) (u : z ∈ ground (reserve F a y c X))
    (v : z ≠ c) : z ∈ available (star F y) a c X Z H σ := by
  obtain ⟨t,i,j⟩ := mem_ground.mp u
  rcases mem_union.mp i with l | l
  · exact mem_union_left _ (mem_union_left _ (induced_ground _ _ (in_ground l j)))
  obtain ⟨x,m,n⟩ := mem_biUnion.mp l
  obtain ⟨f,g,h⟩ := inside_iff.mp n
  have b := in_ground f j
  have d : a ≠ z := fun e => g (e ▸ j)
  have w : y ≠ z := fun e => h (e ▸ j)
  by_cases k : z ∈ ground (star F y)
  · exact mem_union_left _ (mem_union_left _
      (mem_ordinary.mpr ⟨k,d.symm,v,r.hub.out m b⟩))
  have p : ¬Adj (star F x) y z := fun e => k (e.shift r.hub.hard.size).right
  by_cases q : x ∈ Z
  · obtain ⟨_,_,_,_,s⟩ := r.long _ q
    have e := (s.spoke_or_center b d w).resolve_left p
    subst z
    exact mem_union_right _ (mem_image_of_mem σ (mem_filter.mpr ⟨q,k,v⟩))
  obtain ⟨_,_,s⟩ := r.short _ m q
  have e := (s.spoke_or_center b d w).resolve_left p
  subst z
  exact mem_union_left _ (mem_union_right _ (r.meets _ m q ⟨k,v⟩))

theorem Routes.bounds (r : Routes F a y c X Z H σ) :
    #(reserve F a y c X) ≤ #(extended (star F y) a c X H) + #Z ∧
    (#(reserve F a y c X) = #(extended (star F y) a c X H) + #Z →
      c ∈ ground (reserve F a y c X) ∧ ∀ x ∈ Z, Absent (star F y) c (σ x)) := by
  let G := star F y
  let V := available G a c X Z H σ
  let U := unseen G c Z σ
  have n := r.hub.forest.2 _ (Subset.refl _) r.hub.reserve_some
  rw [values_id] at n
  have b : ground (reserve F a y c X) ⊆ insert c V := by
    intro z m
    by_cases q : z = c
    · exact mem_insert.mpr (.inl q)
    exact mem_insert_of_mem (r.available_at m q)
  have p := (card_le_card b).trans (card_insert_le _ _)
  have q : #V ≤ #(extended (star F y) a c X H) + #U := by
    rw [r.extended_size]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) card_image_le)
  have s : U ⊆ Z := filter_subset _ _
  have := card_le_card s
  refine ⟨by omega,fun e => ⟨?_,?_⟩⟩
  · by_contra v
    have l : ground (reserve F a y c X) ⊆ V :=
      fun _ i => r.available_at i (fun g => v (g ▸ i))
    have := card_le_card l
    omega
  have f : U = Z := eq_of_subset_of_card_le s (by omega)
  intro x m
  exact (mem_filter.mp (show x ∈ U from f ▸ m)).2

end Representatives.Positions.Forests.ApexProof
