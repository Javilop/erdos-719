module

public import UniqueMarket
import all PrivateDirections

/-! Assign each request to at least one endpoint. A U pivot pays every U neighbour. For two isolated U components we use the same common order as for two V components. -/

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


def wants (φ : α → ℕ) (k l : Pattern α) (e : Entry α) : Prop :=
  if UClass k then UClass l ∧ (IsPivot k ∨ ¬IsPivot l ∧ Earlier φ e.2 e.1)
  else UClass l ∨ Earlier φ e.2 e.1

def Market.Need (Z : Market Y) (I : Piece α) (φ : α → ℕ) (e : Entry α) : Prop :=
  ∃ J ∈ Z.parts, Linked Y Z.queue I J e ∧ wants φ (Z.kind I) (Z.kind J) e

def Market.pending (Z : Market Y) (I : Piece α) (φ : α → ℕ) :=
  (Z.queue I).filter fun e => ¬Z.Need I φ e

def Market.attached (Z : Market Y) (I : Piece α) :=
  Z.parts.filter fun J => ¬UClass (Z.kind I) ∧ UClass (Z.kind J) ∧
    ∃ e, Linked Y Z.queue I J e

def Market.allowance (Z : Market Y) (I : Piece α) := credit #I (Z.kind I)
def Market.incoming (Z : Market Y) (I : Piece α) := ∑ J ∈ Z.attached I, Z.allowance J
def Market.outgoing (Z : Market Y) (I : Piece α) :=
  if I ∈ Z.parts.biUnion Z.attached then Z.allowance I else 0

theorem mem_pending :
    e₁ ∈ Z.pending I φ ↔ e₁ ∈ Z.queue I ∧ ¬Z.Need I φ e₁ := mem_filter

theorem mem_attached : J ∈ Z.attached I ↔ J ∈ Z.parts ∧ ¬UClass (Z.kind I) ∧
    UClass (Z.kind J) ∧ ∃ e, Linked Y Z.queue I J e := mem_filter

theorem Market.no_transfer (h : ¬UClass (Z.kind I)) : Z.outgoing I = 0 := by
  apply ite_eq_right
  intro i
  obtain ⟨_,_,a⟩ := mem_biUnion.mp i
  exact h (mem_attached.mp a).2.2.1

theorem Market.out_le (Z : Market Y) (I : Piece α) : Z.outgoing I ≤ Z.allowance I := by
  unfold outgoing
  split <;> omega

theorem Market.link_no_transfer (j : J ∈ Z.parts) (h : UClass (Z.kind J))
    (l : Linked Y Z.queue I J e₁) : Z.outgoing I = 0 := by
  apply ite_eq_right
  intro k
  obtain ⟨N,z,a⟩ := mem_biUnion.mp k
  obtain ⟨i,p,q,e,t⟩ := mem_attached.mp a
  exact p ((Market.neighbour i j z q l t.reverse) ▸ h)

theorem Market.balance (Z : Market Y) :
    ∑ I ∈ Z.parts, Z.incoming I = ∑ I ∈ Z.parts, Z.outgoing I := by
  have d : (Z.parts : Set (Piece α)).PairwiseDisjoint Z.attached := by
    intro I i J j n
    apply disjoint_left.mpr
    intro N x y
    obtain ⟨l,_,u,e,t⟩ := mem_attached.mp x
    obtain ⟨_,_,_,f,s⟩ := mem_attached.mp y
    exact n (Market.neighbour l i j u t.reverse s.reverse)
  have f : Z.parts.filter (fun I => I ∈ Z.parts.biUnion Z.attached) =
      Z.parts.biUnion Z.attached := by
    ext I
    rw [mem_filter]
    refine ⟨And.right,fun x => ⟨?_,x⟩⟩
    obtain ⟨_,_,j⟩ := mem_biUnion.mp x
    exact (mem_attached.mp j).1
  unfold incoming outgoing
  rw [←sum_filter,f,sum_biUnion d]

theorem Market.assigned (o : Orders Z.ground Ω) (q : φ ∈ Ω) (i : I ∈ Z.parts)
    (j : J ∈ Z.parts) (l : Linked Y Z.queue I J e₁) :
    Z.Need I φ e₁ ∨ Z.Need J φ e₁.swap := by
  have f := Z.actual l.2.1.2
  have e := o.assign q (Subset.trans subset_union_right f) (Subset.trans subset_union_left f)
    l.2.1.2.twin.swap
  suffices wants φ (Z.kind I) (Z.kind J) e₁ ∨ wants φ (Z.kind J) (Z.kind I) e₁.swap from
    this.imp (fun a => ⟨J,j,l,a⟩) (fun a => ⟨I,i,l.reverse,a⟩)
  simp only [wants,Prod.fst_swap,Prod.snd_swap]
  by_cases a : UClass (Z.kind I) <;> by_cases b : UClass (Z.kind J)
  · simp only [a,b,true_and]
    by_cases c : IsPivot (Z.kind I)
    · exact .inl (.inl c)
    by_cases d : IsPivot (Z.kind J)
    · exact .inr (.inl d)
    exact e.imp (fun h => .inr ⟨d,h⟩) (fun h => .inr ⟨c,h⟩)
  · simp [a,b]
  · simp [a,b]
  simpa [a,b] using e

theorem Market.selected_label (i : I ∈ Z.parts) (h : UClass (Z.kind I))
    (n : Z.Need I φ e₁) :
    Z.outgoing I = 0 ∧ (IsPivot (Z.kind I) ∨ Earlier φ e₁.2 e₁.1) ∧
      ∀ ψ e, Z.Need I ψ e → e = e₁ := by
  obtain ⟨J,j,l,r⟩ := n
  rw [wants,ite_eq_left h] at r
  refine ⟨Market.link_no_transfer j r.1 l,r.2.imp_right And.right,?_⟩
  rintro ψ e ⟨N,m,k,_⟩
  have q := Market.neighbour i m j h k l
  subst N
  exact Market.single_request i j h r.1 k l

end PrivateCover.Full.Unique
