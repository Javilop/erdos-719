module

public import ApexStage

/-! Counting mixed rows and discarded matches, including every extra saving when another leaf is missed. -/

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

def missed (X H : Row α) (W : Family α) := (X \ H) \ ground W

theorem Stage.outer_bound (s : Stage F a y c X Z H σ J R) :
    #R + #H + #(missed X H (J ∪ R)) ≤ #(retained a c R) + #X := by
  have v : VertexCover (R \ retained a c R) ((X \ H) ∩ ground (J ∪ R)) := by
    intro t m
    obtain ⟨_,i,j,k⟩ := s.discarded m
    exact ⟨_,mem_inter.mpr ⟨i,k⟩,j⟩
  have b := v.bound (Subset.refl _) (s.extension.right.shrink sdiff_subset)
  have f := card_sdiff_add_card_eq_card (retained_sub a c R)
  have g := card_sdiff_add_card_eq_card s.routes.sub
  have h := card_sdiff_add_card_inter (X \ H) (ground (J ∪ R))
  unfold missed
  omega

theorem Hub.one_at (h : Hub F a y c X) (p : t ∈ star F y) (u : ¬Disjoint X t) :
    #(X ∩ t) = 1 := by
  obtain ⟨x,m,n⟩ := not_disjoint_iff.mp u
  obtain ⟨z,f,rfl⟩ := in_edge h.link.size p n
  have l := h.no_second m f
  have e : X ∩ ({x,z} : Row α) = {x} := by
    ext v
    simp only [mem_inter,mem_insert,mem_singleton]
    grind only
  rw [e,card_singleton]

theorem Hub.mixed_count (h : Hub F a y c X) (u : A ⊆ star F y) (q : Matching A) :
    #(clearRows X A) + #(usedAt X A) = #A := by
  let L := A \ clearRows X A
  have e : usedAt X A = L.biUnion (fun t => X ∩ t) := by
    ext x
    constructor
    · intro m
      obtain ⟨i,j⟩ := mem_inter.mp m
      obtain ⟨_,k,l⟩ := mem_ground.mp j
      exact mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨k,fun r =>
        disjoint_left.mp (mem_clearRows.mp r).2 i l⟩,mem_inter.mpr ⟨i,l⟩⟩
    intro m
    obtain ⟨_,i,j⟩ := mem_biUnion.mp m
    obtain ⟨r,s⟩ := mem_inter.mp j
    exact mem_inter.mpr ⟨r,in_ground (mem_sdiff.mp i).1 s⟩
  have d : Set.PairwiseDisjoint ↑L (fun t => X ∩ t) := by
    intro t i v j n
    exact (q _ (mem_sdiff.mp i).1 _ (mem_sdiff.mp j).1 n).mono inter_subset_right inter_subset_right
  have w : ∀ t ∈ L, #(X ∩ t) = 1 := by
    intro t i
    obtain ⟨r,s⟩ := mem_sdiff.mp i
    exact h.one_at (u r) (fun m => s (mem_clearRows.mpr ⟨r,m⟩))
  rw [e,card_biUnion d,sum_const_nat w,mul_one,add_comm]
  exact card_sdiff_add_card_eq_card (clear_sub _ _)

theorem Stage.inner_count (s : Stage F a y c X Z H σ J R) :
    #(clearRows X (selected a c J R)) + #(usedAt X (selected a c J R)) =
      #J + #(retained a c R) :=
  (s.hub.mixed_count s.chosen s.matching).trans s.selected_size

theorem Stage.extra_count (s : Stage F a y c X Z H σ J R) :
    #(clearRows X (retained a c R)) + #(usedAt X (retained a c R)) = #(retained a c R) :=
  s.hub.mixed_count ((retained_sub _ _ _).trans s.extension.extra)
    (s.extension.right.shrink (retained_sub _ _ _))

end Representatives.Positions.Forests.ApexProof
