module

public import UniqueInvoice
import all PrivateDirections

/-! Full-support charts for the small components. Any target is tested through its intersection with the displayed support. -/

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


def insideMask (m n : ℕ) := m &&& n == m

theorem inside_iff : insideMask m₁ m₂ = true ↔ bits m₁ ⊆ bits m₂ := by
  rw [insideMask,beq_iff_eq]
  constructor
  · intro j i hi
    have f : i ∈ bits (m₁ &&& m₂) := by rwa [j]
    rw [mem_bits,Nat.testBit_and,Bool.and_eq_true] at f
    exact mem_bits.mpr f.2
  intro s
  apply bits_inj
  ext i
  rw [mem_bits,Nat.testBit_and,Bool.and_eq_true,←mem_bits,←mem_bits]
  exact ⟨And.left,fun g => ⟨g,s g⟩⟩

theorem inside_bound (g : insideMask m₁ m₂ = true) : m₁ ≤ m₂ := by
  have h : m₁ &&& m₂ ≤ m₂ := Nat.and_le_right
  rwa [beq_iff_eq.mp (show m₁ &&& m₂ == m₁ from g)] at h

theorem exists_bits (I : Finset ℕ) : ∃ i, bits i = I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,bits_empty⟩
  | @insert a s _ ih =>
    obtain ⟨m,e⟩ := ih
    exact ⟨2 ^ a ||| m,by rw [bits_or,bits_single,e,singleton_union]⟩

theorem chart_empty (s : Says X u m₁) (h : #u = #(bits m₁)) : X.core = ∅ := by
  have f := s.1.size 0
  have j : X.val 0 = X.core := by ext a;simp [Finite.mem_val,bits_empty]
  have z : left m₁ 0 = m₁ := by simp [left]
  rw [s.2,z,j] at f
  have k := card_sdiff_add_card_eq_card (show X.core ⊆ u from by
    rw [←s.2];exact subset_union_left)
  exact card_eq_zero.mp (by omega)

theorem no_core (x : X.core = ∅) (h : Legal X m₁) :
    (X.val m₁).image X.label = bits m₁ := by
  have f := h.images 0
  have j : X.val 0 = ∅ := by ext a;simp [Finite.mem_val,bits_empty,x]
  simpa only [j,sdiff_empty,left,Nat.and_zero,Nat.xor_zero] using f

theorem size_exact (x : X.core = ∅) (h : Legal X m₁) : #(X.val m₁) = #(bits m₁) := by
  rw [←no_core x h]
  symm
  exact card_image_of_injOn fun _ a _ b => X.inj
    (((Finite.mem_val.mp a).resolve_left (by simp [x])).1)
    (((Finite.mem_val.mp b).resolve_left (by simp [x])).1)

theorem inside_val (X : Chart α) (h : insideMask m₁ m₂ = true) : X.val m₁ ⊆ X.val m₂ := by
  intro a i
  exact Finite.mem_val.mpr ((Finite.mem_val.mp i).imp_right fun j => ⟨j.1,inside_iff.mp h j.2⟩)

omit [DecidableEq α] in
theorem inside_legal (l : Legal X m₂) (h : insideMask m₁ m₂ = true) : Legal X m₁ :=
  (inside_iff.mp h).trans l

theorem project (x : X.core = ∅) (h : Legal X m₁) (t : Row α) :
    ∃ i ≤ m₁, insideMask i m₁ = true ∧ X.val i = t ∩ X.val m₁ := by
  obtain ⟨i,e⟩ := exists_bits ((t ∩ X.val m₁).image X.label)
  have f : insideMask i m₁ = true := inside_iff.mpr (by rw [e,←no_core x h];exact image_mono _ inter_subset_right)
  refine ⟨i,inside_bound f,f,?_⟩
  ext a
  constructor
  · intro b
    obtain ⟨u,l⟩ := (Finite.mem_val.mp b).resolve_left (by simp [x])
    rw [e] at l
    obtain ⟨q,r,z⟩ := mem_image.mp l
    exact X.inj (((Finite.mem_val.mp (mem_inter.mp r).2).resolve_left (by simp [x])).1) u z ▸ r
  intro a'
  have l := (Finite.mem_val.mp (mem_inter.mp a').2).resolve_left (by simp [x])
  exact (val_named l.1).mpr (by rw [e];exact mem_image_of_mem _ a')

theorem near_projection (g : X.val m₁ = t ∩ X.val m₂) (h : insideMask a₁ m₂ = true)
    (l : Legal X a₁) (s : #(X.val a₁) = 4) :
    near a₁ m₁ = false ↔ Avoid 4 t (X.val a₁) := by
  rw [l.avoid s,g,Avoid,Avoid,inter_comm t (X.val a₁),←inter_assoc]
  have j : X.val a₁ ∩ t ⊆ X.val m₂ := inter_subset_left.trans (inside_val _ h)
  rw [inter_eq_left.mpr j]

end PrivateCover.Full.Unique
