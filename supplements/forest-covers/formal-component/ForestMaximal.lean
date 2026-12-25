module

public import ForestEdges

/-! A maximal packing at strict expansion supplies an ordinary forest meeting every row in an edge. This part of Corollary 8 does not use a triple reduction. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

namespace Forests

variable {ι β γ : Type*} [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
  {X Y Z : Finset ι} {r₀ : ι → Row β} {π : β → α} {ρ : α → γ} {i₀ j₀ : ι}
  {f₀ : ι → Family β} {s₀ t₀ u₀ v₀ : Row β} {x₀ y₀ z₀ w₀ : β}

def Dominating (F A : Family α) := ∀ t ∈ F, ∃ u ∈ A, Touch t u

def InForest (F D : Family α) := Forest D ∧ ∀ t ∈ F, Hits D t

theorem Tiling.hit (h : Tiling t B) (k : #t = 4) (m : Touch t u) : Hits B u := by
  have v := h.1
  rw [demand,ite_eq_left k] at v
  obtain ⟨p,q,n,e⟩ := card_eq_two.mp v
  have a : p ∈ B := by rw [e];simp
  have b : q ∈ B := by rw [e];simp
  by_cases r : p ⊆ u
  · exact ⟨p,a,r⟩
  by_cases s : q ⊆ u
  · exact ⟨q,b,s⟩
  obtain ⟨x,c,d⟩ := not_subset.mp r
  obtain ⟨y,f,g⟩ := not_subset.mp s
  have z := m.missing k ((h.2.1 _ a).1 c) d ((h.2.1 _ b).1 f) g
  exact False.elim (disjoint_left.mp (h.2.2 p a q b n) c (z.symm ▸ f))

omit [DecidableEq α] in
theorem Tiling.full (h : Tiling t B) (m : t ⊆ u) : Hits B u := by
  have c := card_pos.mp (by rw [h.1,demand]; split <;> decide : 0 < #B)
  obtain ⟨p,a⟩ := c
  exact ⟨p,a,((h.2.1 _ a).1).trans m⟩

theorem maximal_forest (o : ∀ t ∈ A, #t = 4) (a : Dominating F A)
    (d : ∀ B ⊆ A, B.Nonempty → 2 * #B + 1 ≤ #(ground B)) :
    ∃ D, InForest F D := by
  have p : Counts id A := fun _ h => .inr (o _ h)
  have s : Spacious id id A := by
    intro B m k
    rw [sum_const_nat (fun i l => show demand (id i) = 2 from ite_eq_left (o _ (m l))),
      Nat.mul_comm,values_id]
    exact d B m k
  obtain ⟨f,h⟩ := feasible p s
  refine ⟨_,h.to_forest,?_⟩
  intro t m
  obtain ⟨u,i,l⟩ := a _ m
  obtain ⟨q,c,b⟩ := (h.1 u i).hit (o _ i) l.flip
  exact ⟨q,mem_raw.mpr ⟨u,i,c⟩,b⟩

theorem dominate_of_maximal (o : ∀ t ∈ F, #t = 4) (l : Packing A)
    (a : ∀ t ∈ F, t ∉ A → ¬Packing (insert t A)) : Dominating F A := by
  intro t m
  by_cases q : t ∈ A
  · exact ⟨t,q,by rw [Touch,inter_self,o _ m];decide⟩
  by_contra ng
  apply a t m q
  intro x i y j n
  rcases mem_insert.mp i with rfl | b <;> rcases mem_insert.mp j with rfl | c
  · exact False.elim (n rfl)
  · exact not_touch.mp fun h => ng ⟨_,c,h⟩
  · exact not_touch.mp fun h => ng ⟨_,b,h.flip⟩
  exact l _ b _ c n

end Forests

end Representatives.Positions
