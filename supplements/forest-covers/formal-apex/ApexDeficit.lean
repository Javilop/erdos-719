module

public import ApexFive

/-! A single argument for both parities in Lemma 3. The extended matching forces equality in the forest edge bound. -/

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


theorem Extension.apart (h : Extension G V J R) : Disjoint J R := by
  apply disjoint_left.mpr
  intro t i m
  obtain ⟨x,_,y,n,rfl⟩ := h.across _ m
  exact n ((mem_induced.mp (h.inside i)).2 (mem_insert_of_mem (mem_singleton_self _)))

theorem Rigid.residual (h : Rigid G) (s : J ⊆ G) (p : Matching J) (e : J.Nonempty)
    (a : VertexCover (G \ J) C) : #J < #C := by
  by_contra! ng
  exact h.stuck ⟨_,s,e,p,C,ng,fun _ m n _ => a _ (mem_sdiff.mpr ⟨m,n⟩)⟩

theorem Rigid.cover_outside (h : Rigid G) (s : J ⊆ G) (p : Matching J) (e : J.Nonempty)
    (a : VertexCover (induced G V \ J) C) (k : ground G ⊆ V ∪ X) :
    #J < #C + #X := by
  apply lt_of_lt_of_le _ (card_union_le C X)
  apply h.residual s p e
  intro t m
  obtain ⟨i,n⟩ := mem_sdiff.mp m
  by_cases b : t ⊆ V
  · exact (a t (mem_sdiff.mpr ⟨mem_induced.mpr ⟨i,b⟩,n⟩)).more subset_union_left
  obtain ⟨x,r,q⟩ := not_subset.mp b
  exact ⟨x,mem_union_right _ ((mem_union.mp (k (in_ground i r))).resolve_left q),r⟩

theorem forest_few (d : Forest D) (a : ground D ⊆ V) (b : V.Nonempty) : #D < #V := by
  by_cases c : D.Nonempty
  · have z := d.2 D (Subset.refl _) c
    rw [values_id] at z
    exact lt_of_lt_of_le z (card_le_card a)
  rw [not_nonempty_iff_eq_empty.mp c,card_empty]
  exact card_pos.mpr b

theorem Extension.nonempty (h : Extension G V J R) (a : V.Nonempty) :
    (J ∪ R).Nonempty := by
  apply card_pos.mp
  rw [card_union_of_disjoint h.apart]
  have := h.balance
  have := card_pos.mpr a
  omega

theorem Rigid.tight (h : Rigid G) (a : V.Nonempty) (o : Forest (induced G V))
    (p : Extension G V J R) (g : ground G ⊆ V ∪ X) (k : #X ≤ 2) :
    #X = 2 ∧ #(induced G V) + 1 = #V ∧ Matching (induced G V \ J) := by
  let L := induced G V \ J
  obtain ⟨C,c,σ,q⟩ := konig (o.shrink (show L ⊆ induced G V from sdiff_subset))
  have b : VertexCover (induced G V \ (J ∪ R)) C := by
    intro t l
    obtain ⟨i,n⟩ := mem_sdiff.mp l
    exact c t (mem_sdiff.mpr ⟨i,fun m => n (mem_union_left R m)⟩)
  have f := h.cover_outside p.both p.matching (p.nonempty a) b g
  rw [card_union_of_disjoint p.apart] at f
  have z := forest_few o (induced_ground G V) a
  have u := p.balance
  have v : #L + #J = #(induced G V) := card_sdiff_add_card_eq_card p.inside
  have w := card_le_card q.sub
  have l := q.count
  have j : pairsOf C σ = L := eq_of_subset_of_card_le q.sub (by omega)
  exact ⟨by omega,by omega,by change Matching L;rw [←j];exact q.match⟩

end Representatives.Positions.Forests.ApexProof
