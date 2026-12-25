module

public import ApexProfiles

/-! Exact descriptions of the two small graphs. The optional edges on a short path may omit at most one pair. -/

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

variable {v₀ : ℕ → α} {i₀ j₀ k₀ l₀ : ℕ}


theorem Strip.edges (h : Strip G a b n v₀) (P : Row α → Prop)
    (ab : Adj G a b → P {a,b}) (fa : ∀ i < n, Adj G a (v₀ i) → P {a,v₀ i})
    (fb : ∀ i < n, Adj G b (v₀ i) → P {b,v₀ i})
    (r : ∀ i, i+1 < n → P {v₀ i,v₀ (i+1)}) : ∀ t ∈ G, P t := by
  have f : ∀ x, Adj G a x → P {a,x} := by
    intro x e
    by_cases g : x = b
    · subst x;exact ab e
    obtain ⟨i,t,rfl⟩ := h.classify e.right e.1.symm g
    exact fa i t e
  have g : ∀ x, Adj G b x → P {b,x} := by
    intro x e
    by_cases d : x = a
    · subst x;rw [pair_comm];exact ab e.flip
    obtain ⟨i,t,rfl⟩ := h.classify e.right d e.1.symm
    exact fb i t e
  intro t m
  obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp (h.graph.size _ m)
  have e : Adj G x y := ⟨d,m⟩
  by_cases xa : x = a
  · subst x;exact f y e
  by_cases xb : x = b
  · subst x;exact g y e
  by_cases ya : y = a
  · subst y;rw [pair_comm];exact f x e.flip
  by_cases yb : y = b
  · subst y;rw [pair_comm];exact g x e.flip
  obtain ⟨i,u,rfl⟩ := h.classify e.left xa xb
  obtain ⟨j,v,rfl⟩ := h.classify e.right ya yb
  rcases h.edge_indices u v e with w | w
  · rw [←w];exact r _ (by omega)
  rw [←w,pair_comm];exact r _ (by omega)

structure Short (G : Family α) (a b i j k : α) : Prop where
  order : a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ b ≠ i ∧ b ≠ j ∧ b ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k
  ai : Adj G a i
  bi : Adj G b i
  ak : Adj G a k
  bk : Adj G b k
  ij : Adj G i j
  jk : Adj G j k
  left : Adj G a j ∨ (Adj G a b ∧ Adj G b j)
  right : Adj G b j ∨ (Adj G b a ∧ Adj G a j)
  edges : ∀ t ∈ G,
    t = {a,i} ∨ t = {b,i} ∨ t = {a,k} ∨ t = {b,k} ∨ t = {i,j} ∨ t = {j,k} ∨ t = {a,b} ∨ t = {a,j} ∨ t = {b,j}

structure Long (G : Family α) (a b i j k l w : α) : Prop where
  order : a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l ∧ a ≠ w ∧ b ≠ i ∧ b ≠ j ∧ b ≠ k ∧ b ≠ l ∧ b ≠ w ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ i ≠ w ∧ j ≠ k ∧ j ≠ l ∧ j ≠ w ∧ k ≠ l ∧ k ≠ w ∧ l ≠ w
  ai : Adj G a i
  bi : Adj G b i
  aj : Adj G a j
  bj : Adj G b j
  al : Adj G a l
  bl : Adj G b l
  aw : Adj G a w
  bw : Adj G b w
  ij : Adj G i j
  jk : Adj G j k
  kl : Adj G k l
  lw : Adj G l w
  edges : ∀ t ∈ G,
    t = {a,i} ∨ t = {b,i} ∨ t = {a,j} ∨ t = {b,j} ∨ t = {a,l} ∨ t = {b,l} ∨ t = {a,w} ∨ t = {b,w} ∨ t = {i,j} ∨ t = {j,k} ∨ t = {k,l} ∨ t = {l,w}

end Representatives.Positions.Forests.ApexProof
