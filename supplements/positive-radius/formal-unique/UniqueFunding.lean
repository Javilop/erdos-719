module

public import UniqueRouting
import all PrivateDirections

/-! Local invoices are evaluated on each order. Transferred allowances are counted once on each side of the global inequality. -/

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


def Funded (Z : Market Y) (I : Piece α) (Ω : Finset (α → ℕ)) :=
  ∃ P : (α → ℕ) → Piece α,
    (∀ φ ∈ Ω, Invoice Y I (Z.pending I φ) (P φ)) ∧
    3 * (∑ φ ∈ Ω, #(P φ)) + Z.outgoing I * #Ω ≤ (5 * #I + Z.incoming I) * #Ω

theorem Invoice.enlarge (h : Invoice Y I s₁ A) (s : s₁ ⊆ Z.queue I)
    (f : Faces 4 B) (p : ∀ e ∈ s₁, Z.Need I φ e → Hits B (e.1 ∪ e.2)) :
    Invoice Y I (Z.pending I φ) (A ∪ B) := by
  refine ⟨fun x i => (mem_union.mp i).elim (h.faces x) (f x),?_⟩
  intro t i m
  rcases h.test _ i (fun x => m (hit_mono x subset_union_left)) with a | ⟨x,y,z⟩
  · exact .inl a
  refine .inr ⟨x,y,fun q => mem_pending.mpr ⟨s (z q),fun n => ?_⟩⟩
  have g := p _ (z q) n
  rw [label_row] at g
  exact m (hit_mono g subset_union_right)

theorem enlarge_price {m w : ℕ} (a : Price Y I s₁ m) (s : s₁ ⊆ Z.queue I)
    (f : Faces 4 B) (p : ∀ e ∈ s₁, Z.Need I φ e → Hits B (e.1 ∪ e.2)) (b : #B ≤ w) :
    ∃ P, Invoice Y I (Z.pending I φ) P ∧ 3 * #P + m ≤ 5 * #I + 3 * w := by
  obtain ⟨A,h,k⟩ := a
  exact ⟨_,h.enlarge s f p,by have := card_union_le A B; omega⟩

theorem fund_by {m : ℕ} (w : (α → ℕ) → ℕ)
    (a : ∀ φ ∈ Ω, ∃ P, Invoice Y I (Z.pending I φ) P ∧
      3 * #P + m ≤ 5 * #I + 3 * w φ)
    (b : 3 * (∑ φ ∈ Ω, w φ) + Z.outgoing I * #Ω ≤ (m + Z.incoming I) * #Ω) :
    Funded Z I Ω := by
  have h : ∀ φ, ∃ P, φ ∈ Ω → Invoice Y I (Z.pending I φ) P ∧
      3 * #P + m ≤ 5 * #I + 3 * w φ := by
    intro φ
    by_cases q : φ ∈ Ω
    · obtain ⟨P,j⟩ := a φ q
      exact ⟨P,fun _ => j⟩
    exact ⟨∅,fun x => False.elim (q x)⟩
  choose P k using h
  refine ⟨P,fun φ j => (k φ j).1,?_⟩
  have g := sum_le_sum (s := Ω) (fun φ j => (k φ j).2)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum Ω w 3,sum_const,sum_const] at g
  have c : #Ω • m = m * #Ω := by simp [Nat.mul_comm]
  have d : #Ω • (5 * #I) = 5 * #I * #Ω := by simp [Nat.mul_comm]
  rw [c,d] at g
  rw [Nat.add_mul] at b ⊢
  omega

theorem fund_direct {m : ℕ} (a : Price Y I s₁ m)
    (s : ∀ φ ∈ Ω, s₁ ⊆ Z.pending I φ) (b : Z.outgoing I ≤ m) :
    Funded Z I Ω := by
  obtain ⟨A,x,r⟩ := a
  refine ⟨fun _ => A,fun φ i => x.mono (s φ i),?_⟩
  have q : ∑ _φ ∈ Ω, #A = #A * #Ω := by simp [Nat.mul_comm]
  rw [q,←Nat.mul_assoc,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem fund_unchanged (i : I ∈ Z.parts) (n : ∀ φ ∈ Ω, ∀ e, ¬Z.Need I φ e) :
    Funded Z I Ω :=
  fund_direct (Z.terms _ i).base
    (fun φ h _ j => mem_pending.mpr ⟨j,n φ h _⟩) (Z.out_le I)

omit [Nonempty α] in
theorem one_face (n : Twin e₁) : ∃ f : Row α, #f = 3 ∧ f ⊆ e₁.1 ∪ e₁.2 := by
  obtain ⟨x,h⟩ := card_pos.mp (by rw [n.right];decide : 0 < #e₁.2)
  refine ⟨insert x e₁.1,?_,insert_subset (mem_union_right _ h) subset_union_left⟩
  rw [card_insert_of_notMem (disjoint_left.mp n.sep.symm h),n.left]

omit [Nonempty α] in
theorem one_payment (n : Twin e₁) :
    ∃ B, Faces 4 B ∧ Hits B (e₁.1 ∪ e₁.2) ∧ #B ≤ 1 := by
  obtain ⟨p,h,s⟩ := one_face n
  exact ⟨{p},fun x j => by rw [mem_singleton.mp j,h],⟨p,mem_singleton_self _,s⟩,by simp⟩

end PrivateCover.Full.Unique
