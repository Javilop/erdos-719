module

public import UniqueScreen
import all PrivateDirections

/-! A payment certificate checks every possible projection. Two visible points identify a potential request unless there is a third. -/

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


def response (D : Sheet) (Q : Pose) (n : ℕ) :=
  (n.bitIndices.any fun i =>
    let b := left n (2 ^ i)
    decide (#(bits b) = 3) && visible D n b) ||
  (Q.any fun e => e.1 == left n e.2 && decide (#(bits e.2) = 2) && visible D n e.2)

def testRow (D : Sheet) (Q : Pose) (A : List ℕ) (n : ℕ) :=
  decide (4 < #(bits n)) || (A.any fun f => insideMask f n) ||
    (D.modes.any fun G => emptyState G n && (short D G || twoMarks D n)) ||
    (decide (#(bits n) = 4) && (D.modes.any fun G => lightState G n && short D G) && response D Q n)

def priceCheck (D : Sheet) (Q : Pose) (A : List ℕ) (m : ℕ) :=
  decide (3 * A.length + m ≤ 5 * D.start.length) &&
    (A.all fun i => insideMask i D.support && decide (#(bits i) = 3)) &&
    (List.range (D.support+1)).all (testRow D Q A)

theorem respond (h : Trusted Y X D') (ok : accepted D' = true) (l : Legal X m₁)
    (w : response D' G m₁ = true) :
    2 ≤ #(marks Y (group X D') (X.val m₁)) ∧
    (#(marks Y (group X D') (X.val m₁)) = 2 → label Y (group X D') (X.val m₁) ∈ roster X G) := by
  rcases Bool.or_eq_true _ _ |>.mp w with f | f
  · obtain ⟨i,_,x⟩ := List.any_eq_true.mp f
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp x
    have d := card_le_card (visible_marks h ok b)
    have z := inside_legal l ((Bool.and_eq_true _ _ |>.mp b).1)
    rw [size_exact h.empty z,of_decide_eq_true a] at d
    omega
  obtain ⟨e,j,g⟩ := List.any_eq_true.mp f
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  have v := visible_marks h ok g.2
  have z := inside_legal l ((Bool.and_eq_true _ _ |>.mp g.2).1)
  have f : #(X.val e.2) = 2 := (size_exact h.empty z).trans g.1.2
  refine ⟨f.ge.trans (card_le_card v),fun a => ?_⟩
  have d := eq_of_subset_of_card_le v (a.le.trans f.ge)
  refine mem_roster.mpr ⟨e,j,Prod.ext ?_ d⟩
  change X.val e.1 = X.val m₁ \ marks Y (group X D') (X.val m₁)
  rw [g.1.1,val_left h.empty,d]

theorem row_screen (h : Trusted Y X D') (ok : accepted D' = true) (l : Legal X m₁)
    (n : X.val m₁ = t ∩ X.val D'.support) (size : #t = 4)
    (r : testRow D' G L m₁ = true) (m : ¬ Hits (space X L) t) :
    Excused Y (group X D') (roster X G) t := by
  have v : #(X.val m₁) = #(bits m₁) := size_exact h.empty l
  have g : X.val m₁ ⊆ t := n ▸ inter_subset_left
  simp only [testRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at r
  rcases r with ((f | f) | f) | ⟨⟨b,x⟩,y⟩
  · have := card_le_card g
    omega
  · obtain ⟨i,j,a⟩ := List.any_eq_true.mp f
    exact False.elim (m ⟨_,in_space j,(inside_val _ a).trans g⟩)
  · exact .inl (from_emptyState h ok l n size f)
  have e := eq_of_subset_of_card_le g (by omega)
  rw [←e]
  exact .inr ⟨from_lightState h ok l rfl x,respond h ok l y⟩

theorem price_from_masks (h : Trusted Y X D') (ok : accepted D' = true)
    (f : priceCheck D' G L a₁ = true) :
    Price Y (group X D') (roster X G) a₁ := by
  simp only [priceCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at f
  obtain ⟨⟨b,c⟩,d⟩ := f
  refine ⟨space X L,⟨?_,?_⟩,?_⟩
  · intro p i
    obtain ⟨j,g,rfl⟩ := mem_space.mp i
    rw [size_exact h.empty (inside_legal h.legal (c j g).1),(c j g).2]
  · intro t a m
    obtain ⟨i,e,g,z⟩ := project h.empty h.legal t
    exact row_screen h ok (inside_legal h.legal g) z (Y.frame.size _ a)
      (d i (List.mem_range.mpr (Nat.lt_succ_of_le e))) m
  rw [count_group h ok]
  have z : #(space X L) ≤ L.length := (List.toFinset_card_le _).trans (by simp)
  omega

end PrivateCover.Full.Unique
