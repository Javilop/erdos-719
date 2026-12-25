module

public import ApexChains

/-! Deleting two named points from a rigid link forces both points to occur and the remaining graph to be a path. -/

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

variable {v₀ : ℕ → α} {i₀ j₀ k₀ l₀ : ℕ}

theorem line_of_two_matchings (d : Forest D) (p : ground D ⊆ V) (b : #D + 1 = #V)
    (m : Matching J) (r : Matching (D \ J)) : ∃ v, Line D V #V v := by
  have a : ∃ x ∈ V, #(uses D x) ≤ 1 := by
    by_cases h : D.Nonempty
    swap
    · obtain ⟨x,g⟩ := card_pos.mp (by omega : 0 < #V)
      exact ⟨x,g,by simp [uses,not_nonempty_iff_eq_empty.mp h]⟩
    obtain ⟨x,g,y,n,q⟩ := d.leaf h
    have e : ∀ t ∈ uses D x, t = {x,y} := by
      intro t f
      obtain ⟨i,j⟩ := mem_uses.mp f
      have z := insert_subset j (singleton_subset_iff.mpr (q t i j))
      exact (eq_of_subset_of_card_le z (by rw [d.1 _ i,card_pair_eq_two_iff.mpr n.symm])).symm
    exact ⟨x,p g,card_le_one.mpr (fun _ s _ t => (e _ s).trans (e _ t).symm)⟩
  obtain ⟨x,i,j⟩ := a
  obtain ⟨v,f,_⟩ := line_from d p b (two_matchings m r) i j
  exact ⟨v,f⟩

def rest (G : Family α) (a b : α) := ground G \ {a,b}

structure Strip (G : Family α) (a b : α) (n : ℕ) (v : ℕ → α) : Prop where
  graph : Rigid G
  diff : a ≠ b
  first : a ∈ ground G
  second : b ∈ ground G
  path : Line (induced G (rest G a b)) (rest G a b) n v

theorem Rigid.path (h : Rigid G) (d : Forest (induced G (rest G a b))) :
    ∃ n v, Strip G a b n v := by
  let V := rest G a b
  let X := ground G ∩ ({a,b} : Row α)
  have f : V ⊆ ground G := sdiff_subset
  have w : ground G ⊆ V ∪ X := by
    intro x i
    by_cases m : x ∈ ({a,b} : Row α)
    · exact mem_union_right _ (mem_inter.mpr ⟨i,m⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨i,m⟩)
  have z : a ∉ V := fun i => (mem_sdiff.mp i).2 (mem_insert_self _ _)
  have k : #X ≤ 2 := (card_le_card inter_subset_right).trans (card_le_two)
  have n : V.Nonempty := by
    apply card_pos.mp
    have := (card_le_card w).trans (card_union_le _ _)
    have := h.order
    omega
  obtain ⟨J,R,p,_⟩ := complete_matching h.expands f d z
  obtain ⟨u,v,q⟩ := h.tight n d p w k
  have y : X = {a,b} := eq_of_subset_of_card_le inter_subset_right
    ((card_le_two).trans u.symm.le)
  have b' : ({a,b} : Row α) ⊆ ground G := y ▸ (show X ⊆ ground G from inter_subset_left)
  have r : a ≠ b := card_pair_eq_two_iff.mp (by rw [←y,u])
  obtain ⟨v₀,l⟩ := line_of_two_matchings d (induced_ground G V) v p.left q
  exact ⟨#V,v₀,h,r,b' (mem_insert_self _ _),b' (mem_insert_of_mem (mem_singleton_self _)),l⟩

theorem Strip.size (h : Strip G a b n v₀) : #(ground G) = n + 2 := by
  have p := card_sdiff_add_card_eq_card (insert_subset h.first (singleton_subset_iff.mpr h.second))
  rw [card_pair_eq_two_iff.mpr h.diff] at p
  exact p.symm.trans (congrArg (· + 2) h.path.size)

theorem Strip.large (h : Strip G a b n v₀) : 3 ≤ n := by
  have := h.size
  have := h.graph.order
  omega

theorem Strip.swap (h : Strip G a b n v₀) : Strip G b a n v₀ := by
  refine ⟨h.graph,h.diff.symm,h.second,h.first,?_⟩
  rw [show rest G b a = rest G a b by unfold rest;rw [pair_comm]]
  exact h.path

theorem Strip.reverse (h : Strip G a b n v₀) : Strip G a b n (fun i => v₀ (n-1-i)) :=
  ⟨h.graph,h.diff,h.first,h.second,h.path.reverse⟩

end Representatives.Positions.Forests.ApexProof
