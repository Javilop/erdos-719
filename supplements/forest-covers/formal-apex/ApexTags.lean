module

public import ApexLedger

/-! Classify outside labels by their owner. Only one designated leaf can use a nonterminal long edge. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions.Forests.ApexProof
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F G D A B T J R Q M P E L U : Family α}
  {W X Y Z C H I K V S t u p q r s : Row α}
  {a b c d e f g h i j k l x y z v w a' b' c' x' y' : α} {m n : ℕ}

variable {σ : α → α} {G₀ : Family α} {P₀ : Row α}

def TipLabel (G : Family α) (a b : α) (t : Row α) :=
  ∃ i j k l w, Long G a b i j k l w ∧ t = {i,j}

def EdgeClaim (F : Family α) (a y : α) (X Z P₀ : Row α) (x : α) (t : Row α) :=
  t ∈ inside (star F x) a y ∧
    (x ∉ Z ∨ TipLabel (star F x) a y t ∨
      (x ∈ P₀ ∧ ∀ z ∈ X, z ∉ Z → t ∉ inside (star F z) a y))

def PointClaim (F : Family α) (a y : α) (H : Row α) (σ : α → α) (x z : α) :=
  Begins (star F x) a y z ∨ (x ∈ H ∧ σ x = z)

def Tagged (F : Family α) (a y : α) (X Z H : Row α) (σ : α → α) (G₀ : Family α)
    (P₀ : Row α) (x : α) (t : Row α) :=
  EdgeClaim F a y X Z P₀ x t ∨
  (∃ z, PointClaim F a y H σ x z ∧ t = {a,z}) ∨
  (∃ z, ({x,z} : Row α) ∈ G₀ ∧ t = {y,z})

theorem Begins.adjacent (h : Begins G a b i) : Adj G b i := by
  rcases h with ⟨_,_,u⟩ | ⟨_,_,_,_,u⟩ <;> exact u.bi

theorem Routes.claim_not_y (r : Routes F a y c X Z H σ) (p : PointClaim F a y H σ x z) :
    y ≠ z := by
  rcases p with h | ⟨m,rfl⟩
  · exact h.adjacent.1
  obtain ⟨_,_,u⟩ := r.marked m
  exact u.order.2.2.2.2.2.1

theorem Routes.point_unique (r : Routes F a y c X Z H σ) (u : x ∈ X) (v : z ∈ X)
    (d : x ≠ z) (p : PointClaim F a y H σ x i) (q : PointClaim F a y H σ z j) : i ≠ j := by
  intro t
  subst j
  rcases p with f | ⟨m,n⟩ <;> rcases q with g | ⟨k,l⟩
  · exact r.hub.hard.no_common (r.hub.apart _ u _ v) d f g
  · exact (r.absent _ k).1 (l ▸ (f.adjacent.shift r.hub.hard.size).right)
  · exact (r.absent _ m).1 (n ▸ (g.adjacent.shift r.hub.hard.size).right)
  exact d (r.unique m k (n.trans l.symm))

theorem Hub.terminal_private (h : Hub F a y c X) (u : x ∈ X) (v : z ∈ X)
    (d : x ≠ z) (p : TipLabel (star F x) a y t) : t ∉ inside (star F z) a y := by
  obtain ⟨_,_,_,_,_,k,rfl⟩ := p
  exact h.hard.terminal (h.apart _ u _ v) d k (h.shapes _ v)

theorem Routes.short_private (r : Routes F a y c X Z H σ) (u : x ∈ X) (v : z ∈ X)
    (d : x ≠ z) (b : x ∉ Z) (f : z ∉ Z) (p : t ∈ inside (star F x) a y) :
    t ∉ inside (star F z) a y := by
  obtain ⟨i,k,g⟩ := r.short _ u b
  obtain ⟨_,_,h⟩ := r.short _ v f
  rcases g.inner p with rfl | rfl
  · exact r.hub.hard.shorts_apart (r.hub.apart _ u _ v) d g h
  rw [pair_comm]
  exact r.hub.hard.shorts_apart (r.hub.apart _ u _ v) d g.reverse h

theorem Routes.edge_unique (r : Routes F a y c X Z H σ) (u : x ∈ X) (v : z ∈ X)
    (d : x ≠ z) (l : #P₀ ≤ 1) (p : EdgeClaim F a y X Z P₀ x t)
    (q : EdgeClaim F a y X Z P₀ z t) : False := by
  rcases p with ⟨i,b|b|⟨b,w⟩⟩
  · rcases q with ⟨j,f|f|⟨_,k⟩⟩
    · exact r.short_private u v d b f i j
    · exact r.hub.terminal_private v u d.symm f i
    exact k x u b i
  · exact r.hub.terminal_private u v d b q.1
  rcases q with ⟨j,f|f|⟨m,_⟩⟩
  · exact w z v f j
  · exact r.hub.terminal_private v u d.symm f i
  exact d (card_le_one.mp l _ b _ m)

end Representatives.Positions.Forests.ApexProof
