module

public import UniqueFunding
import all PrivateDirections

/-! Settling clear components and both U classes. An isolated U component can pay one extra face in at most half the orders, if needed. -/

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


theorem Market.Need.live (h : Z.Need I φ e₁) : Live Y Z.queue I e₁ := by
  obtain ⟨_,_,l,_⟩ := h
  exact l.2.1

theorem fund_clear (i : I ∈ Z.parts) (k : Z.kind I = .clear) : Funded Z I Ω := by
  have g := (Z.terms _ i).shape
  rw [k] at g
  apply fund_unchanged i
  intro φ _ e a
  exact notMem_empty e ((show Z.queue I = ∅ from g) ▸ a.live.1)

theorem fund_pivot (i : I ∈ Z.parts) (k : Z.kind I = .pivot R a) :
    Funded Z I Ω := by
  by_cases q : ∃ φ ∈ Ω, ∃ e, Z.Need I φ e
  swap
  · exact fund_unchanged i (fun φ j e h => q ⟨φ,j,e,h⟩)
  obtain ⟨φ,_,e,h⟩ := q
  have g := (Z.terms _ i).shape
  rw [k] at g
  have l := (g e h.live.1).2.2
  obtain ⟨y,_,z⟩ := Market.selected_label i (by rw [k];trivial) h
  apply fund_direct l _ (by rw [y];decide)
  intro ψ _ f j
  obtain ⟨n,m⟩ := mem_erase.mp j
  exact mem_pending.mpr ⟨m,fun x => n (z _ _ x)⟩

theorem fund_hand (i : I ∈ Z.parts) (k : Z.kind I = .hand R H)
    (o : Orders Z.ground Ω) : Funded Z I Ω := by
  by_cases q : ∃ φ ∈ Ω, ∃ e, Z.Need I φ e
  swap
  · exact fund_unchanged i (fun φ j e h => q ⟨φ,j,e,h⟩)
  obtain ⟨φ,_,e,h⟩ := q
  have g := (Z.terms _ i).base
  rw [k] at g
  change Price Y I (Z.queue I) 2 at g
  have u : UClass (Z.kind I) := by rw [k];trivial
  have p : ¬IsPivot (Z.kind I) := by rw [k];exact id
  obtain ⟨y,_,z⟩ := Market.selected_label i u h
  apply fund_by (m := 2) (fun ψ => occurs (Earlier ψ e.2 e.1))
  · intro ψ _
    by_cases w : Earlier ψ e.2 e.1
    · obtain ⟨B,f,x,b⟩ := one_payment h.live.2.twin
      exact enlarge_price g (Subset.refl _) f
        (fun _ _ l => by rw [z _ _ l];exact x) (by simpa [occurs,w] using b)
    obtain ⟨A,l,d⟩ := g
    refine ⟨A,l.mono ?_,by omega⟩
    intro f j
    refine mem_pending.mpr ⟨j,fun r => w ?_⟩
    have d := (Market.selected_label i u r).2.1.resolve_left p
    rw [z _ _ r] at d
    exact d
  have l := Z.actual h.live.2
  have a := o.half (Subset.trans subset_union_right l) (Subset.trans subset_union_left l)
    h.live.2.twin.swap
  rw [y,Nat.zero_mul,Nat.add_mul]
  omega

theorem Market.receives (h : ¬UClass (Z.kind I)) (x : Z.Need I φ e₁) :
    (∃ J ∈ Z.attached I, Linked Y Z.queue I J e₁) ∨ Earlier φ e₁.2 e₁.1 := by
  obtain ⟨J,j,l,w⟩ := x
  rw [wants,ite_eq_right h] at w
  exact w.imp_left fun a => ⟨J,mem_attached.mpr ⟨j,h,a,_,l⟩,l⟩

theorem Market.positive (m : J ∈ Z.attached I) : 1 ≤ Z.allowance J := by
  have h := (mem_attached.mp m).2.2.1
  unfold allowance
  cases k : Z.kind J <;> rw [k] at h <;> simp [UClass] at h <;> simp [credit]

theorem Market.neighbours_le (Z : Market Y) (I : Piece α) :
    #(Z.attached I) ≤ Z.incoming I := by
  have e := sum_le_sum (s := Z.attached I) (fun J j => Market.positive j)
  simpa [Market.incoming] using e

end PrivateCover.Full.Unique
