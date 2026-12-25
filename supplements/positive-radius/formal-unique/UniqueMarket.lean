module

public import UniqueLast
import all PrivateDirections

/-! A common finite market of joint requests. Each U component has at most one neighbour, with only one label possible between two U components. -/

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


structure Market (Y : Scene 4 F M) where
  parts : Finset (Piece α)
  queue : Piece α → Roster α
  kind : Piece α → Pattern α
  div : Division Y M parts
  best : Best Y
  terms : ∀ I ∈ parts, Deal Y I (queue I) (kind I)

theorem market_exists (o : Best Y) : Nonempty (Market Y) := by
  obtain ⟨B,d⟩ := division o.opt Y
  have h : ∀ I, ∃ Q K, I ∈ B → Deal Y I Q K := by
    intro I
    by_cases i : I ∈ B
    · obtain ⟨Q,K,a⟩ := local_deal o.opt (d.inside _ i) (d.shape _ i)
      exact ⟨Q,K,fun _ => a⟩
    exact ⟨∅,.clear,fun x => False.elim (i x)⟩
  choose Q K k using h
  exact ⟨B,Q,K,d,o,k⟩

def UClass : Pattern α → Prop
  | .hand _ _ | .pivot _ _ => True
  | _ => False

def IsPivot : Pattern α → Prop
  | .pivot _ _ => True
  | _ => False

def footprint : Pattern α → Row α
  | .grid r D => r ∪ D
  | .ring r p q => r ∪ (p ∪ q)
  | _ => ∅

def Market.ground (Z : Market Y) := F.biUnion id ∪ Z.parts.biUnion (footprint ∘ Z.kind)

variable {Z : Market Y}

theorem Market.inside (Z : Market Y) (i : I ∈ Z.parts) :
    footprint (Z.kind I) ⊆ Z.ground :=
  fun _ m => mem_union_right _ (mem_biUnion.mpr ⟨I,i,m⟩)

theorem Market.actual (Z : Market Y) (h : Real Y I e₁) : e₁.1 ∪ e₁.2 ⊆ Z.ground := by
  obtain ⟨t,i,_,rfl⟩ := h
  rw [label_row]
  exact fun _ m => mem_union_left _ (mem_biUnion.mpr ⟨t,i,m⟩)

omit [Nonempty α] in
theorem Linked.reverse {Q : Piece α → Roster α} (g : Linked Y Q I J e₁) :
    Linked Y Q J I e₁.swap := ⟨g.1.symm,g.2.2,g.2.1⟩

omit [Nonempty α] in
theorem u_common (k : Deal Y I s₁ K) (h : UClass K)
    (x : e₁ ∈ s₁) (y : e₂ ∈ s₁) (m : Twin e₁) (n : Twin e₂) :
    e₁.2 = e₂.2 ∧ ∃ a ∈ e₁.1, a ∈ e₂.1 := by
  have g := k.shape
  cases K with
  | hand r H =>
    obtain ⟨c,l⟩ := g
    obtain ⟨p,a⟩ := l _ x
    obtain ⟨q,b⟩ := l _ y
    refine ⟨p.trans q.symm,?_⟩
    by_contra ng
    have d : Disjoint e₁.1 e₂.1 := disjoint_left.mpr fun _ i j => ng ⟨_,i,j⟩
    have z := card_le_card (union_subset a b)
    rw [card_union_of_disjoint d,m.left,n.left,c] at z
    omega
  | pivot r a =>
    obtain ⟨p,m,_⟩ := g _ x
    obtain ⟨q,n,_⟩ := g _ y
    exact ⟨p.trans q.symm,a,m,n⟩
  | _ => exact False.elim h

theorem Market.neighbour (i : I ∈ Z.parts) (j : J ∈ Z.parts) (l : N ∈ Z.parts)
    (h : UClass (Z.kind I)) (x : Linked Y Z.queue I J e₁) (y : Linked Y Z.queue I N e₂) :
    J = N := by
  obtain ⟨q,a,m,n⟩ := u_common (Z.terms _ i) h x.2.1.1 y.2.1.1
    x.2.1.2.twin y.2.1.2.twin
  exact Real.unique Z.div Z.best j l x.2.2.2 y.2.2.2 q m n

theorem Market.single_request (i : I ∈ Z.parts) (j : J ∈ Z.parts)
    (h : UClass (Z.kind I)) (k : UClass (Z.kind J)) (x : Linked Y Z.queue I J e₁)
    (y : Linked Y Z.queue I J e₂) : e₁ = e₂ := by
  have a := (u_common (Z.terms _ i) h x.2.1.1 y.2.1.1 x.2.1.2.twin y.2.1.2.twin).1
  have b := (u_common (Z.terms _ j) k x.2.2.1 y.2.2.1 x.2.2.2.twin y.2.2.2.twin).1
  exact Prod.ext b a

end PrivateCover.Full.Unique
