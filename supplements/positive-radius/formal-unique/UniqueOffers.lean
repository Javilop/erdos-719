module

public import UniqueCases
import all PrivateDirections

/-! Lifting the numerical prices to actual deals. On the B five-cycle only two disjoint nonedges are needed as possible omissions. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

open _root_.PrivateCover.Full.Finite

variable {X : Chart α} {T : Board} {L W V : List ℕ} {a₁ a₂ m₁ m₂ b₁ j₁ j₂ : ℕ}

variable {Y : Scene 4 F M} {D' : Sheet} {G H' : Pose} {j' : Slot} {i' : Entry α}


theorem projected_size (h : Trusted Y X D') (i : insideMask m₁ D'.support = true)
    (w : #(bits m₁) = m₂) : #(X.val m₁) = m₂ :=
  (size_exact h.empty (inside_legal h.legal i)).trans w

theorem val_disjoint (h : X.core = ∅) (b : m₁ &&& m₂ = 0) : Disjoint (X.val m₁) (X.val m₂) := by
  apply disjoint_left.mpr
  intro a i j
  have x := ((Finite.mem_val.mp i).resolve_left (by simp [h])).2
  have y := ((Finite.mem_val.mp j).resolve_left (by simp [h])).2
  have z : X.label a ∈ bits (m₁ &&& m₂) := by
    rw [mem_bits,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨mem_bits.mp x,mem_bits.mp y⟩
  rw [b,bits_empty] at z
  exact notMem_empty _ z

theorem smaller_roster (h : Trusted Y X D') (i : insideMask j'.1 D'.support = true)
    (n : (G.all fun e => decide (e ∈ H') && e.1 != j'.1 &&
      insideMask e.1 D'.support) = true) :
    roster X G ⊆ (roster X H').erase (readSlot X j') := by
  intro e l
  obtain ⟨a,m,rfl⟩ := mem_roster.mp l
  have k := List.all_eq_true.mp n _ m
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at k
  refine mem_erase.mpr ⟨?_,in_roster k.1.1⟩
  intro f
  exact k.1.2 (((inside_legal h.legal k.2).inj (inside_legal h.legal i)).mp (Prod.mk.inj f).1)

theorem one_deal (h : Trusted Y X single1) : HasDeal Y (group X single1) := by
  refine hand_deal (X.val 3) (X.val 28) (price_from_masks h single1Accepted single1Price0)
    (projected_size h (by decide +kernel) (by decide +kernel)) ?_
  intro e j
  obtain ⟨z,i,rfl⟩ := mem_roster.mp j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl <;> exact ⟨rfl,inside_val _ (by decide +kernel)⟩

theorem a_cycle_deal (h : Trusted Y X aCycle) : HasDeal Y (group X aCycle) :=
  clear_deal (by simpa only [roster,List.map_nil,List.toFinset_nil] using
    price_from_masks h aCycleAccepted aCyclePrice0)

theorem a_grid_deal (h : Trusted Y X aGrid) : HasDeal Y (group X aGrid) := by
  have s : #(X.val 16) = 1 := projected_size h (by decide +kernel) (by decide +kernel)
  obtain ⟨a,l⟩ := card_pos.mp (by omega : 0 < #(X.val 16))
  refine pivot_deal (X.val 36) a (price_from_masks h aGridAccepted aGridPrice0) ?_
  intro e j
  obtain ⟨z,i,rfl⟩ := mem_roster.mp j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl
  · exact ⟨rfl,inside_val X (by decide +kernel) l,
      (price_from_masks h aGridAccepted aGridPrice1).mono
        (smaller_roster h (by decide +kernel) (by decide +kernel))⟩
  · exact ⟨rfl,inside_val X (by decide +kernel) l,
      (price_from_masks h aGridAccepted aGridPrice2).mono
        (smaller_roster h (by decide +kernel) (by decide +kernel))⟩
  exact ⟨rfl,inside_val X (by decide +kernel) l,
    (price_from_masks h aGridAccepted aGridPrice3).mono
      (smaller_roster h (by decide +kernel) (by decide +kernel))⟩

theorem b_cycle_deal (h : Trusted Y X bCycle) : HasDeal Y (group X bCycle) := by
  have a : #(X.val 24) = 2 := projected_size h (by decide +kernel) (by decide +kernel)
  have b : #(X.val 3) = 2 := projected_size h (by decide +kernel) (by decide +kernel)
  have c : #(X.val 36) = 2 := projected_size h (by decide +kernel) (by decide +kernel)
  apply ring_deal (r := X.val 24) (p := X.val 3) (q := X.val 36)
    ⟨a,b,val_disjoint h.empty (by decide +kernel)⟩
    ⟨a,c,val_disjoint h.empty (by decide +kernel)⟩
    (val_disjoint h.empty (by decide +kernel))
  · simpa [roster,readSlot] using price_from_masks h bCycleAccepted bCyclePrice0
  simpa [roster,readSlot] using price_from_masks h bCycleAccepted bCyclePrice1

theorem b_grid_deal (h : Trusted Y X bGrid) : HasDeal Y (group X bGrid) := by
  have d : #(group X bGrid) = 2 := count_group h bGridAccepted
  refine grid_deal (X.val 24) (X.val 67) (s₁ := roster X [(24,3),(24,65),(24,66)]) ?_
    (projected_size h (by decide +kernel) (by decide +kernel)) ?_
    (val_disjoint h.empty (by decide +kernel)) d.ge ?_
  · rw [d]
    exact price_from_masks h bGridAccepted bGridPrice0
  · rw [d]
    exact projected_size h (by decide +kernel) (by decide +kernel)
  intro e j
  obtain ⟨z,i,rfl⟩ := mem_roster.mp j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl | rfl <;> exact ⟨rfl,inside_val _ (by decide +kernel)⟩

theorem path_deal (h : Trusted Y X path3) : HasDeal Y (group X path3) :=
  clear_deal (by simpa only [roster,List.map_nil,List.toFinset_nil] using
    price_from_masks h path3Accepted path3Price0)

theorem a_triangle_deal (h : Trusted Y X aTriangle) : HasDeal Y (group X aTriangle) :=
  clear_deal (by simpa only [roster,List.map_nil,List.toFinset_nil] using
    price_from_masks h aTriangleAccepted aTrianglePrice0)

end PrivateCover.Full.Unique
