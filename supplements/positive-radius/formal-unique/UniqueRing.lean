module

public import UniqueBuyers
import all PrivateDirections

/-! Only two disjoint possible omissions need to be tracked on the B cycle. If both are required we add one face. -/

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


def bothCost (Z : Market Y) (I : Piece α) (R C E : Row α) (φ : α → ℕ) :=
  occurs (Z.Need I φ (R,C) ∧ Z.Need I φ (R,E))

theorem ring_order (d : Twin (R,C)) (q : Z.queue I = {(R,C),(R,E)})
    (p : Price Y I {(R,C)} 1) (r : Price Y I {(R,E)} 1) (φ : α → ℕ) :
    ∃ P, Invoice Y I (Z.pending I φ) P ∧ 3 * #P + 1 ≤ 5 * #I + 3 * bothCost Z I R C E φ := by
  by_cases a : Z.Need I φ (R,C)
  swap
  · obtain ⟨A,x,b⟩ := p
    have s : ({(R,C)} : Roster α) ⊆ Z.pending I φ :=
      singleton_subset_iff.mpr (mem_pending.mpr ⟨by rw [q];simp,a⟩)
    exact ⟨A,x.mono s,by omega⟩
  by_cases b : Z.Need I φ (R,E)
  swap
  · obtain ⟨A,x,l⟩ := r
    have s : ({(R,E)} : Roster α) ⊆ Z.pending I φ :=
      singleton_subset_iff.mpr (mem_pending.mpr ⟨by rw [q];simp,b⟩)
    exact ⟨A,x.mono s,by omega⟩
  obtain ⟨B,f,x,l⟩ := one_payment d
  apply enlarge_price p (by rw [q];simp) f _ (by simpa [bothCost,occurs,a,b] using l)
  intro e i _
  rw [mem_singleton.mp i]
  exact x

omit [Nonempty α] in
theorem occurs_mono {P Q : Prop} (p : P → Q) : occurs P ≤ occurs Q := by
  by_cases a : P
  · simp [occurs,a,p a]
  simp [occurs,a]

theorem ring_without (o : Orders Z.ground Ω) (h : ¬UClass (Z.kind I))
    (i : C ⊆ Z.ground) (j : R ⊆ Z.ground) (k : E ⊆ Z.ground)
    (n : Twin (R,C)) (m : Twin (R,E)) (s : Disjoint C E) (z : Z.incoming I = 0) :
    3 * (∑ φ ∈ Ω, bothCost Z I R C E φ) ≤ #Ω := by
  have p := Z.neighbours_le I
  have u : Z.attached I = ∅ := card_eq_zero.mp (by omega)
  have f : ∀ φ e, Z.Need I φ e → Earlier φ e.2 e.1 := by
    intro φ e l
    exact (Market.receives h l).resolve_left (by simp [u])
  refine le_trans (Nat.mul_le_mul_left 3 (sum_le_sum ?_)) (o.last i j k n.swap m.swap s)
  intro φ _
  exact occurs_mono fun l => ⟨f _ _ l.1,f _ _ l.2⟩

theorem ring_one (o : Orders Z.ground Ω) (h : ¬UClass (Z.kind I))
    (i : C ⊆ Z.ground) (j : R ⊆ Z.ground) (k : E ⊆ Z.ground)
    (n : Twin (R,C)) (m : Twin (R,E)) (s : Disjoint C E) (z : Z.incoming I = 1) :
    2 * (∑ φ ∈ Ω, bothCost Z I R C E φ) ≤ #Ω := by
  have p : #(Z.attached I) ≤ 1 := (Z.neighbours_le I).trans z.le
  by_cases u : ∃ J ∈ Z.attached I, Linked Y Z.queue I J (R,C)
  swap
  · refine le_trans (Nat.mul_le_mul_left 2 (sum_le_sum ?_)) (o.half i j n.swap)
    intro φ _
    exact occurs_mono fun l => (Market.receives h l.1).resolve_left u
  obtain ⟨J,a,b⟩ := u
  have f : ¬∃ L ∈ Z.attached I, Linked Y Z.queue I L (R,E) := by
    rintro ⟨L,l,r⟩
    have e := card_le_one.mp p J a L l
    subst L
    obtain ⟨d,_,y,_⟩ := mem_attached.mp a
    obtain ⟨_,x,q,w⟩ := u_common (Z.terms _ d) y b.2.2.1 r.2.2.1 b.2.2.2.twin r.2.2.2.twin
    exact disjoint_left.mp s q w
  refine le_trans (Nat.mul_le_mul_left 2 (sum_le_sum ?_)) (o.half k j m.swap)
  intro φ _
  exact occurs_mono fun l => (Market.receives h l.2).resolve_left f

theorem fund_ring (i : I ∈ Z.parts) (q : Z.kind I = .ring R C E)
    (o : Orders Z.ground Ω) : Funded Z I Ω := by
  have h : ¬UClass (Z.kind I) := by rw [q];exact id
  have d := Z.inside i
  have t := (Z.terms _ i).shape
  rw [q] at d t
  change R ∪ (C ∪ E) ⊆ Z.ground at d
  have l := Subset.trans subset_union_left d
  have k := Subset.trans subset_union_right d
  have a := Subset.trans subset_union_left k
  have b := Subset.trans subset_union_right k
  obtain ⟨n,m,s,f,p,r⟩ := t
  apply fund_by (bothCost Z I R C E) (fun φ _ => ring_order n f p r φ)
  rw [Market.no_transfer h,Nat.zero_mul,Nat.add_zero]
  by_cases z : Z.incoming I = 0
  · simpa [z] using ring_without o h a l b n m s z
  by_cases y : Z.incoming I = 1
  · have x := ring_one o h a l b n m s y
    rw [y]
    omega
  have x : ∑ φ ∈ Ω, bothCost Z I R C E φ ≤ ∑ _φ ∈ Ω, 1 := by
    refine sum_le_sum ?_
    intro φ _
    unfold bothCost occurs
    split <;> decide
  simp at x
  exact (Nat.mul_le_mul_left _ x).trans (Nat.mul_le_mul_right _ (by omega))

end PrivateCover.Full.Unique
