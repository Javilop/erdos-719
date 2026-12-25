module

public import UniqueExtras
import all PrivateDirections

/-! If the incoming allowance reaches the number of grid rows, buy every column except one. Otherwise use the common orders and the supplements. -/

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


theorem grid_order (k : Deal Y I (Z.queue I) (.grid R C))
    (d : E ⊆ C) (a : ∀ e, Z.Need I φ e → ∃ x ∈ e.2, x ∈ E) :
    ∃ P, Invoice Y I (Z.pending I φ) P ∧
      3 * #P + 2 * #I ≤ 5 * #I + 3 * #E := by
  obtain ⟨m,_,n,_,h⟩ := k.shape
  obtain ⟨B,f,x,l⟩ := by_point d m n
  apply enlarge_price k.base (Subset.refl _) f _ x
  intro e i j
  rw [(h _ i).1]
  exact l _ (a _ j)

theorem fund_grid (i : I ∈ Z.parts) (q : Z.kind I = .grid R C)
    (o : Orders Z.ground Ω) : Funded Z I Ω := by
  have h : ¬UClass (Z.kind I) := by rw [q];exact id
  have d := Z.inside i
  have k := Z.terms _ i
  rw [q] at d k
  change R ∪ C ⊆ Z.ground at d
  obtain ⟨m,e,n,_,l⟩ := k.shape
  by_cases a : #I ≤ Z.incoming I
  · have j := card_pos.mp (by omega : 0 < #C)
    have v := card_erase_add_one (pick_mem j)
    have b : #(trim C) = #I := by unfold trim;omega
    apply fund_by (m := 2 * #I) (fun _ => #(trim C))
    · intro φ _
      exact grid_order k (trim_sub C) fun _ x => trim_cover (l _ x.live.1).2 x.live.2.twin.right
    have r : ∑ _φ ∈ Ω, #(trim C) = #I * #Ω := by simp [b,Nat.mul_comm]
    rw [Market.no_transfer h,Nat.zero_mul,Nat.add_zero,r,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  apply fund_by (m := 2 * #I) (fun φ => #(Z.buy I R C φ))
  · intro φ _
    apply grid_order k (Z.buy_sub _ _ _ _)
    intro e x
    obtain ⟨r,s⟩ := l _ x.live.1
    exact Market.buy_hit h x r s
  rw [Market.no_transfer h,Nat.zero_mul,Nat.add_zero]
  exact (Market.buy_cost o (Subset.trans subset_union_right d)
    (Subset.trans subset_union_left d) n.symm m I).trans (Nat.mul_le_mul_right _ (by omega))

theorem all_funded (o : Orders Z.ground Ω) (i : I ∈ Z.parts) : Funded Z I Ω := by
  cases k : Z.kind I with
  | clear => exact fund_clear i k
  | hand r H => exact fund_hand i k o
  | pivot r a => exact fund_pivot i k
  | grid r D => exact fund_grid i k o
  | ring r d e => exact fund_ring i k o

end PrivateCover.Full.Unique
