module

public import ApexResidual

/-! At most two ordinary points. The order-five link supplies the extra ac edge. -/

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


theorem ground_split (G : Family α) (a c : α) (X : Row α) :
    ground G ⊆ ordinary G a c X ∪ insert a (insert c X) := by
  intro t m
  by_cases k : t ∈ insert a (insert c X)
  · exact mem_union_right _ k
  exact mem_union_left _ (mem_sdiff.mpr ⟨m,k⟩)

theorem Rigid.small_ground (h : Rigid G) (l : #(ordinary G a c {x}) ≤ 2) :
    #(ground G) = 5 ∧ c ∈ ground G := by
  let V := ordinary G a c {x}
  have j := ground_split G a c {x}
  have f : #(V ∪ {a,c,x}) ≤ 5 :=
    (card_union_le _ _).trans (Nat.add_le_add l card_le_three)
  have w := h.order
  have t := (card_le_card j).trans f
  have v := eq_of_subset_of_card_le j (f.trans w)
  exact ⟨by omega,by rw [v];simp⟩

theorem Extension.new_outer (p : Extension G (ordinary G a c {x}) J R)
    (r : x ≠ a) (l : x ≠ c) (u : Adj G a c) :
    Central G a c {x} J {{a,c}} := by
  have ga := p.main_away (ordinary_first _ _ _ _)
  have gc := p.main_away (ordinary_next _ _ _ _)
  have gx := p.main_away (ordinary_missing _ _ _ (mem_singleton_self _))
  refine ⟨p.inside,singleton_subset_iff.mpr u.2,disjoint_singleton_right.mpr ?_,?_,?_⟩
  · intro j
    exact (mem_main.mp j).2.1 (mem_insert_self _ _)
  · rw [ground_merge,ground_one,disjoint_singleton_left]
    simp [r,l,gx]
  rw [union_comm,singleton_union]
  apply p.left.add
  apply disjoint_left.mpr
  intro t k
  rcases mem_insert.mp k with rfl | m
  · exact ga
  exact (mem_singleton.mp m).symm ▸ gc

theorem Hub.small_ordinary (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Extension (star F y) (ordinary (star F y) a c {x}) J R)
    (e : x ∉ ground (J ∪ R)) (n : #(ordinary (star F y) a c {x}) ≤ 2) : False := by
  have i := h.selected_edge s p e
  have k := card_pos.mpr (show J.Nonempty from ⟨_,i⟩)
  have l := p.balance
  have r : R = ∅ := card_eq_zero.mp (by omega)
  have u : a ∉ ground (J ∪ R) := by
    rw [r,union_empty]
    exact p.main_away (ordinary_first _ _ _ _)
  have v : ¬Adj (star F y) a x :=
    fun m => u (h.forced_apex s p e (m.flip.shift h.hard.size).flip)
  obtain ⟨size,ca⟩ := h.link.small_ground n
  obtain ⟨xa,_,xc⟩ := h.avoid _ (mem_singleton_self _)
  have g := h.link.five size (h.apex_active s p e) (h.at_y (mem_singleton_self _)) ca
    xa.symm h.places.2.1 xc v
  have q := p.new_outer xa xc g
  apply h.hard.spent s (h.normal q) _ (mem_union_left _ i)
  have := h.tight_endpoint s p e
  rw [q.count,card_singleton]
  omega

end Representatives.Positions.Forests.ApexProof
