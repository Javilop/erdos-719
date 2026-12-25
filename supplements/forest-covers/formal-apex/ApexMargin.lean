module

public import ApexCentral

/-! Ordinary vertices and the two elementary forest margins in Section 5. -/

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


theorem Hub.out (h : Hub F a y c X) (m : x ∈ X) (p : z ∈ ground (star F x)) : z ∉ X :=
  fun l => h.apart _ m _ l p

theorem Hub.at_y (h : Hub F a y c X) (m : x ∈ X) : x ∈ ground (star F y) := by
  obtain ⟨i,p⟩ := h.shapes _ m
  rcases p with ⟨_,_,u⟩ | ⟨_,_,_,_,u⟩ <;> exact (u.bi.shift h.hard.size).left

theorem Hub.ordinary_of (h : Hub F a y c X) (m : x ∈ X) (e : Adj (star F x) y z)
    (u : a ≠ z) (v : c ≠ z) : z ∈ ordinary (star F y) a c X :=
  mem_ordinary.mpr ⟨(e.shift h.hard.size).right,u.symm,v.symm,h.out m e.right⟩

theorem Hub.has_path (_h : Hub F a y c X) (m : x ∈ X) (p : t ∈ inside (star F x) a y) :
    t ∈ reserve F a y c X := mem_union_right _ (mem_biUnion.mpr ⟨x,m,p⟩)

theorem Hub.at_middle (h : Hub F a y c X) (m : x ∈ X)
    (s : Short (star F x) a y i c k) :
    i ∈ ordinary (star F y) a c X ∧ k ∈ ordinary (star F y) a c X := by
  obtain ⟨_,ai,_,ak,_,_,_,ic,_,ck⟩ := s.order
  exact ⟨h.ordinary_of m s.bi ai ic.symm,h.ordinary_of m s.bk ak ck⟩

theorem Hub.at_endpoint (h : Hub F a y c X) (m : x ∈ X)
    (s : Short (star F x) a y c j k) : k ∈ ordinary (star F y) a c X := by
  obtain ⟨_,_,_,ak,_,_,_,_,ck,_⟩ := s.order
  exact h.ordinary_of m s.bk ak ck

theorem Hub.forest_margin (h : Hub F a y c X)
    (v : ordinary (star F y) a c X ⊆ V) (w : V.Nonempty)
    (p : E ⊆ reserve F a y c X) (q : ground E ⊆ V)
    (e : Disjoint (mainGraph (star F y) a c X) E) :
    #(mainGraph (star F y) a c X) + #E < #V := by
  rw [←card_union_of_disjoint e]
  apply forest_few (h.forest.shrink (union_subset subset_union_left p)) _ w
  rw [ground_merge]
  exact union_subset ((induced_ground _ _).trans v) q

theorem Hub.middle_margin (h : Hub F a y c X) (m : x ∈ X)
    (s : Short (star F x) a y i c k) :
    #(mainGraph (star F y) a c X) + 2 ≤ #(ordinary (star F y) a c X) := by
  let V := ordinary (star F y) a c X
  let E : Family α := {{i,c},{k,c}}
  obtain ⟨p,q⟩ := h.at_middle m s
  have l : E ⊆ reserve F a y c X :=
    insert_subset (h.has_path m s.inner_edge) (singleton_subset_iff.mpr (h.has_path m s.reverse.inner_edge))
  have g : ground E ⊆ insert c V := by
    intro z f
    simp only [E,ground_more,ground_one,mem_union,mem_insert,mem_singleton] at f
    rcases f with (rfl | rfl) | (rfl | rfl) <;> simp [V,p,q]
  have d : Disjoint (mainGraph (star F y) a c X) E := by
    apply disjoint_left.mpr
    intro t i j
    apply (mem_main.mp i).2.2.1
    simp only [E,mem_insert,mem_singleton] at j
    rcases j with rfl | rfl <;> simp
  have b := h.forest_margin (subset_insert c V) (insert_nonempty _ _) l g d
  have r : #E = 2 := card_pair_eq_two_iff.mpr (by
    simp only [ne_eq,pair_ident]
    have := s.ends
    grind only)
  rw [r] at b
  exact Nat.le_of_lt_succ (b.trans_le (card_insert_le _ _))

theorem Hub.missing_margin (h : Hub F a y c X) (m : x ∈ X)
    (s : Short (star F x) a y c j k) (p : j ∈ ordinary (star F y) a c X)
    (w : ({j,k} : Row α) ∉ mainGraph (star F y) a c X) :
    #(mainGraph (star F y) a c X) + 2 ≤ #(ordinary (star F y) a c X) := by
  have f : ({j,k} : Row α) ∈ reserve F a y c X := by
    rw [pair_comm];exact h.has_path m s.reverse.inner_edge
  have g := h.forest_margin (Subset.refl _) ⟨_,p⟩ (singleton_subset_iff.mpr f)
    (by rw [ground_one];exact insert_subset p (singleton_subset_iff.mpr (h.at_endpoint m s)))
    (disjoint_singleton_right.mpr w)
  rw [card_singleton] at g
  exact g

end Representatives.Positions.Forests.ApexProof
