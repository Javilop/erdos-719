module

public import ThreeSeats
import all PrivateDirections

/-! Checking augmentations with four, five and six rows. The list of old positions may contain repetitions. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Three
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


theorem pack_list (h : Frame 3 F M) (I : Finset (Row α)) (X : List (Row α))
    (s : ∀ x ∈ X, Scope 3 F M I x) (g : X.Pairwise (Avoid 3)) :
    X.Nodup ∧ Packing 3 X.toFinset := by
  induction X with
  | nil => simp [Packing]
  | cons a X ih =>
    rw [List.forall_mem_cons] at s
    rw [List.pairwise_cons] at g
    obtain ⟨n,p⟩ := ih s.2 g.2
    refine ⟨List.nodup_cons.mpr ⟨fun i => avoids_ne (h.size _ s.1.1) (g.1 a i) rfl,n⟩,?_⟩
    intro u hu v hv e
    rw [List.mem_toFinset,List.mem_cons] at hu hv
    rcases hu with rfl | i <;> rcases hv with rfl | j
    · exact False.elim (e rfl)
    · exact g.1 _ j
    · exact flip (g.1 _ i)
    exact p _ (List.mem_toFinset.mpr i) _ (List.mem_toFinset.mpr j) e

theorem challenge (h : Frame 3 F M) (I : Finset (Row α)) (X : List (Row α))
    (m : #I < X.length) (s : ∀ x ∈ X, Scope 3 F M I x) (g : X.Pairwise (Avoid 3)) :
    False := by
  obtain ⟨n,p⟩ := pack_list h I X s g
  have b : X.toFinset ⊆ remaining 3 F (M \ (M ∩ I)) := by
    intro x e
    obtain ⟨f,j⟩ := s x (List.mem_toFinset.mp e)
    exact scope_iff.mp ⟨f,fun u y a => mem_inter.mpr ⟨y,j _ y a⟩⟩
  have i := maximum_remaining h.size h.sub h.pk h.mx inter_subset_left _ b p
  rw [List.toFinset_card_of_nodup n] at i
  exact Nat.not_lt_of_le (i.trans (card_le_card inter_subset_right)) m

theorem challenge4 (h : Frame 3 F M) (u1 u2 u3 : Row α) (x1 x2 x3 x4 : Row α)
    (sx1 : Scope 3 F M {u1,u2,u3} x1)
    (sx2 : Scope 3 F M {u1,u2,u3} x2)
    (sx3 : Scope 3 F M {u1,u2,u3} x3)
    (sx4 : Scope 3 F M {u1,u2,u3} x4)
    (px1x2 : Avoid 3 x1 x2)
    (px1x3 : Avoid 3 x1 x3)
    (px1x4 : Avoid 3 x1 x4)
    (px2x3 : Avoid 3 x2 x3)
    (px2x4 : Avoid 3 x2 x4)
    (px3x4 : Avoid 3 x3 x4) : False := by
  apply challenge h {u1,u2,u3} [x1,x2,x3,x4]
  · simp only [List.length_cons,List.length_nil]
    have cu1 := card_insert_le u1 ({u2,u3} : Finset (Row α))
    have cu2 := card_insert_le u2 ({u3} : Finset (Row α))
    rw [card_singleton] at cu2
    omega
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨sx1,sx2,sx3,sx4⟩
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    List.Pairwise.nil,and_true]
  exact ⟨⟨px1x2,px1x3,px1x4⟩,
    ⟨px2x3,px2x4⟩,
    px3x4⟩

theorem challenge5 (h : Frame 3 F M) (u1 u2 u3 u4 : Row α) (x1 x2 x3 x4 x5 : Row α)
    (sx1 : Scope 3 F M {u1,u2,u3,u4} x1)
    (sx2 : Scope 3 F M {u1,u2,u3,u4} x2)
    (sx3 : Scope 3 F M {u1,u2,u3,u4} x3)
    (sx4 : Scope 3 F M {u1,u2,u3,u4} x4)
    (sx5 : Scope 3 F M {u1,u2,u3,u4} x5)
    (px1x2 : Avoid 3 x1 x2)
    (px1x3 : Avoid 3 x1 x3)
    (px1x4 : Avoid 3 x1 x4)
    (px1x5 : Avoid 3 x1 x5)
    (px2x3 : Avoid 3 x2 x3)
    (px2x4 : Avoid 3 x2 x4)
    (px2x5 : Avoid 3 x2 x5)
    (px3x4 : Avoid 3 x3 x4)
    (px3x5 : Avoid 3 x3 x5)
    (px4x5 : Avoid 3 x4 x5) : False := by
  apply challenge h {u1,u2,u3,u4} [x1,x2,x3,x4,x5]
  · simp only [List.length_cons,List.length_nil]
    have cu1 := card_insert_le u1 ({u2,u3,u4} : Finset (Row α))
    have cu2 := card_insert_le u2 ({u3,u4} : Finset (Row α))
    have cu3 := card_insert_le u3 ({u4} : Finset (Row α))
    rw [card_singleton] at cu3
    omega
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨sx1,sx2,sx3,sx4,sx5⟩
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    List.Pairwise.nil,and_true]
  exact ⟨⟨px1x2,px1x3,px1x4,px1x5⟩,
    ⟨px2x3,px2x4,px2x5⟩,
    ⟨px3x4,px3x5⟩,
    px4x5⟩

theorem challenge6 (h : Frame 3 F M) (u1 u2 u3 u4 u5 : Row α) (x1 x2 x3 x4 x5 x6 : Row α)
    (sx1 : Scope 3 F M {u1,u2,u3,u4,u5} x1)
    (sx2 : Scope 3 F M {u1,u2,u3,u4,u5} x2)
    (sx3 : Scope 3 F M {u1,u2,u3,u4,u5} x3)
    (sx4 : Scope 3 F M {u1,u2,u3,u4,u5} x4)
    (sx5 : Scope 3 F M {u1,u2,u3,u4,u5} x5)
    (sx6 : Scope 3 F M {u1,u2,u3,u4,u5} x6)
    (px1x2 : Avoid 3 x1 x2)
    (px1x3 : Avoid 3 x1 x3)
    (px1x4 : Avoid 3 x1 x4)
    (px1x5 : Avoid 3 x1 x5)
    (px1x6 : Avoid 3 x1 x6)
    (px2x3 : Avoid 3 x2 x3)
    (px2x4 : Avoid 3 x2 x4)
    (px2x5 : Avoid 3 x2 x5)
    (px2x6 : Avoid 3 x2 x6)
    (px3x4 : Avoid 3 x3 x4)
    (px3x5 : Avoid 3 x3 x5)
    (px3x6 : Avoid 3 x3 x6)
    (px4x5 : Avoid 3 x4 x5)
    (px4x6 : Avoid 3 x4 x6)
    (px5x6 : Avoid 3 x5 x6) : False := by
  apply challenge h {u1,u2,u3,u4,u5} [x1,x2,x3,x4,x5,x6]
  · simp only [List.length_cons,List.length_nil]
    have cu1 := card_insert_le u1 ({u2,u3,u4,u5} : Finset (Row α))
    have cu2 := card_insert_le u2 ({u3,u4,u5} : Finset (Row α))
    have cu3 := card_insert_le u3 ({u4,u5} : Finset (Row α))
    have cu4 := card_insert_le u4 ({u5} : Finset (Row α))
    rw [card_singleton] at cu4
    omega
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨sx1,sx2,sx3,sx4,sx5,sx6⟩
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    List.Pairwise.nil,and_true]
  exact ⟨⟨px1x2,px1x3,px1x4,px1x5,px1x6⟩,
    ⟨px2x3,px2x4,px2x5,px2x6⟩,
    ⟨px3x4,px3x5,px3x6⟩,
    ⟨px4x5,px4x6⟩,
    px5x6⟩

end PrivateCover.Full.Three
