module

public import UniqueGrid
import all PrivateDirections

/-! Add the funded invoices over the entire partition and choose a single order that meets the integral bound. -/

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

variable {B' : Finset (Piece α)} {s₁ s₂ s₃ : Roster α} {e₁ e₂ e₃ : Entry α}

variable [Nonempty α] {Y : Scene 4 F M} {C E L U : Row α}
  {Ω : Finset (α → ℕ)} {φ : α → ℕ} {K : Pattern α} {N : Piece α}

variable {Z : Market Y}


theorem invoices (o : Orders Z.ground Ω) :
    ∃ P : Piece α → (α → ℕ) → Piece α,
      (∀ I ∈ Z.parts, ∀ φ ∈ Ω, Invoice Y I (Z.pending I φ) (P I φ)) ∧
      3 * (∑ φ ∈ Ω, ∑ I ∈ Z.parts, #(P I φ)) ≤ 5 * #M * #Ω := by
  have t : ∀ I, ∃ P : (α → ℕ) → Piece α, I ∈ Z.parts →
      (∀ φ ∈ Ω, Invoice Y I (Z.pending I φ) (P φ)) ∧
      3 * (∑ φ ∈ Ω, #(P φ)) + Z.outgoing I * #Ω ≤ (5 * #I + Z.incoming I) * #Ω := by
    intro I
    by_cases i : I ∈ Z.parts
    · obtain ⟨P,h⟩ := all_funded o i
      exact ⟨P,fun _ => h⟩
    exact ⟨fun _ => ∅,fun x => False.elim (i x)⟩
  choose P h using t
  refine ⟨P,fun I i => (h _ i).1,?_⟩
  have e := sum_le_sum (s := Z.parts) (fun I i => (h I i).2)
  rw [sum_add_distrib,←mul_sum,←sum_mul,←sum_mul,sum_add_distrib,←mul_sum,
    Z.div.count,Z.balance,Nat.add_mul] at e
  rw [sum_comm]
  exact Nat.le_of_add_le_add_right e

omit [Nonempty α] in
theorem below_mean {β : Type*} {L : Finset β} {m : ℕ} (f : β → ℕ) (g : L.Nonempty)
    (h : 3 * (∑ x ∈ L, f x) ≤ m * #L) : ∃ x ∈ L, 3 * f x ≤ m := by
  obtain ⟨x,i,l⟩ := exists_min_image L f g
  refine ⟨x,i,?_⟩
  have e := sum_le_sum (s := L) (fun y j => l y j)
  have a : ∑ _y ∈ L, f x = f x * #L := by simp [Nat.mul_comm]
  rw [a] at e
  have b := (Nat.mul_le_mul_left 3 e).trans h
  rw [←Nat.mul_assoc] at b
  exact Nat.le_of_mul_le_mul_right b (card_pos.mpr g)

theorem Market.cover (Z : Market Y) :
    ∃ A, Faces 4 A ∧ 3 * #A ≤ 5 * #M ∧ ∀ t ∈ F, Hits A t := by
  obtain ⟨Ω,o⟩ := orders_exist Z.ground
  obtain ⟨P,h,g⟩ := invoices o
  obtain ⟨φ,j,l⟩ := below_mean (fun φ => ∑ I ∈ Z.parts, #(P I φ)) o.live g
  let A := fun I => P I φ
  have c : Clears Y Z.parts Z.queue (fun I => Z.pending I φ) (Z.parts.biUnion A) := by
    intro I i J k e t a b
    exact False.elim ((Market.assigned o j i k t).elim (mem_pending.mp a).2 (mem_pending.mp b).2)
  refine ⟨Z.parts.biUnion A,?_,(Nat.mul_le_mul_left 3 card_biUnion_le).trans l,?_⟩
  · intro p i
    obtain ⟨I,d,e⟩ := mem_biUnion.mp i
    exact (h I d φ j).faces _ e
  exact fun _ a => market_cover Z.div Z.best (A := A) (fun I i => h I i φ j)
    (fun _ _ => filter_subset _ _) (fun I i _ m => mem_biUnion.mpr ⟨I,i,m⟩) c a

theorem opt_cover (o : Opt F M) (h₀ : Uniform F) :
    ∃ A, Faces 4 A ∧ 3 * #A ≤ 5 * #M ∧ ∀ t ∈ F, Hits A t := by
  obtain ⟨N,Y,j,h⟩ := best_exists o h₀
  obtain ⟨Z⟩ := market_exists j
  rw [←h]
  exact Z.cover

end PrivateCover.Full.Unique
