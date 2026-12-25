module

public import ApexComplete

/-! Small links, using strict expansion and the cover obtained by omitting one packed edge. -/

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


theorem covered_complement (o : Sets 2 G) (h : J ⊆ G) (p : t ∈ J) (a : u ∈ G)
    (b : u ∉ J) : Meet (ground G \ t) u := by
  by_contra ng
  have k : u ⊆ t :=
    fun x i => by_contra (fun n => ng ⟨x,mem_sdiff.mpr ⟨in_ground a i,n⟩,i⟩)
  exact b (eq_of_subset_of_card_le k (by rw [o u a,o t (h p)]) ▸ p)

theorem Rigid.match_order (h : Rigid G) (a : J ⊆ G) (s : J.Nonempty) (m : Matching J) :
    #J + 3 ≤ #(ground G) := by
  obtain ⟨t,p⟩ := s
  have q := card_sdiff_add_card_eq_card (in_ground (a p))
  rw [h.size _ (a p)] at q
  by_contra! ng
  exact h.stuck ⟨J,a,⟨t,p⟩,m,ground G \ t,by omega,fun _ l n _ => covered_complement h.size a p l n⟩

omit [DecidableEq α] in
theorem single_matching (t : Row α) : Matching ({t} : Family α) := by
  intro _ m _ l n
  exact False.elim (n ((mem_singleton.mp m).trans (mem_singleton.mp l).symm))

theorem Rigid.order (h : Rigid G) : 5 ≤ #(ground G) := by
  obtain ⟨t,p⟩ := h.some
  have a := h.match_order (singleton_subset_iff.mpr p) (singleton_nonempty _) (single_matching _)
  rw [card_singleton] at a
  let X := ground G \ t
  have d : #X + 2 = #(ground G) := by
    have e := card_sdiff_add_card_eq_card (in_ground p)
    rwa [h.size _ p] at e
  have b : ¬Independent G X := by
    intro q
    have l := h.expands X sdiff_subset (card_pos.mp (by omega : 0 < #X)) q
    have k : neighbours G X ⊆ t := by
      intro _ m
      exact by_contra fun n => disjoint_left.mp q.away
        (mem_sdiff.mpr ⟨neighbours_ground _ _ m,n⟩) m
    have w := (card_le_card k).trans (h.size _ p).le
    omega
  unfold Independent at b
  push Not at b
  obtain ⟨x,i,y,j,e⟩ := b
  have k : Disjoint ({x,y} : Row α) t :=
    disjoint_left.mpr fun _ m => by
      rcases mem_insert.mp m with rfl | r
      · exact (mem_sdiff.mp i).2
      rw [mem_singleton.mp r]
      exact (mem_sdiff.mp j).2
  have n : ({x,y} : Row α) ≠ t := fun v => (mem_sdiff.mp i).2 (v ▸ mem_insert_self _ _)
  have f : ground ({t} : Family α) = t := by simp [ground]
  have z := h.match_order (insert_subset e.2 (singleton_subset_iff.mpr p)) (insert_nonempty _ _)
    ((single_matching _).add (by rw [f];exact k))
  rwa [card_pair_eq_two_iff.mpr n] at z

theorem Rigid.independent (h : Rigid G) (p : Independent G X)
    (a : X ⊆ ground G) (s : X.Nonempty) : 2 * #X < #(ground G) := by
  have b := h.expands X a s p
  have r := card_le_card (union_subset a (neighbours_ground G X))
  rw [card_union_of_disjoint p.away] at r
  omega

end Representatives.Positions.Forests.ApexProof
