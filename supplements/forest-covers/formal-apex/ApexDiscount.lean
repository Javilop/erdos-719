module

public import ApexRepriced

/-! Replace the payments on any nonempty set of unchosen ordinary edges through a vertex by a single spoke. -/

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


theorem Hub.discount (h : Hub F a y c X) (p : Central (star F y) a c X J R)
    (u : U ⊆ mainGraph (star F y) a c X \ J) (e : U.Nonempty) (s : ∀ t ∈ U, v ∈ t) :
    ∃ B, Desk (star F y) y X (J ∪ R) B
      (2 + #R + (#(mainGraph (star F y) a c X) - #U + 1)) ∧
        boundary a y c ⊆ B ∧ ({y,v} : Row α) ∈ B := by
  let T := mainGraph (star F y) a c X
  have sub : U ⊆ T := u.trans sdiff_subset
  have n : y ≠ v := by
    obtain ⟨t,m⟩ := e
    have r := in_ground (mem_main.mp (sub m)).1 (s _ m)
    exact fun w => point_link_away F y (w ▸ r)
  have f : Paid (T \ U) (#T - #U) :=
    ⟨edge_sets h.ordinary_forest.1 sdiff_subset,(card_sdiff_of_subset sub).le⟩
  have q : J ⊆ (T \ U) ∪ {{y,v}} := fun _ i =>
    mem_union_left _ (mem_sdiff.mpr ⟨p.inside i,fun m => (mem_sdiff.mp (u m)).2 i⟩)
  have g : ∀ t ∈ T, Hits ((T \ U) ∪ {{y,v}}) (insert y t) := by
    intro t i
    by_cases b : t ∈ U
    · exact ⟨_,mem_union_right _ (mem_singleton_self _),
        insert_subset_insert y (singleton_subset_iff.mpr (s t b))⟩
    exact hit_paid (mem_union_left _ (mem_sdiff.mpr ⟨i,b⟩)) y
  exact ⟨_,h.desk p (f.join (Paid.one n)) q g,subset_union_left.trans subset_union_left,
    mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩

theorem Hub.recycle (h : Hub F a y c X) (p : Central (star F y) a c X J R)
    (i : t ∈ mainGraph (star F y) a c X \ J) (v' : v ∈ t) :
    ∃ B, Desk (star F y) y X (J ∪ R) B (2 + #R + #(mainGraph (star F y) a c X)) ∧
        boundary a y c ⊆ B ∧ ({y,v} : Row α) ∈ B := by
  have k := card_pos.mpr (show (mainGraph (star F y) a c X).Nonempty from
    ⟨t,(mem_sdiff.mp i).1⟩)
  obtain ⟨B,m,u,d⟩ := h.discount p (singleton_subset_iff.mpr i) (singleton_nonempty _)
    (fun _ n => (mem_singleton.mp n).symm ▸ v')
  rw [card_singleton,Nat.sub_add_cancel k] at m
  exact ⟨B,m,u,d⟩

theorem Hub.residual_matching (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Central (star F y) a c {x} J R) (u : ({a,c} : Row α) ∉ J ∪ R)
    (v : #(mainGraph (star F y) a c {x}) ≤ 2*#J + #R - 1) :
    Matching (mainGraph (star F y) a c {x} \ J) := by
  intro t i r l d
  apply disjoint_left.mpr
  intro z b w
  have sub := insert_subset i (singleton_subset_iff.mpr l)
  have q : ∀ t' ∈ ({t,r} : Family α), z ∈ t' := by
    intro _ f
    rcases mem_insert.mp f with rfl | f
    · exact b
    exact (mem_singleton.mp f).symm ▸ w
  obtain ⟨B,m,e,_⟩ := h.discount p sub (insert_nonempty _ _) q
  rw [card_pair_eq_two_iff.mpr d] at m
  have f := card_le_card (sub.trans sdiff_subset)
  rw [card_pair_eq_two_iff.mpr d] at f
  apply h.hard.basic_edge s m _ e u
  rw [p.count]
  omega

end Representatives.Positions.Forests.ApexProof
