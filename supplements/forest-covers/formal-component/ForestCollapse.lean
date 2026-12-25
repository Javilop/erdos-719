module

public import ForestLift
public import ForestBatch

/-! A tight proper subfamily consumes exactly its edge demand under contraction. Any pair contraction costs at most one point of support. -/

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

def crush (D : Row α) (z : α) (x : α) := if x ∈ D then z else x

def need (r₀ : ι → Row β) (X : Finset ι) := ∑ i ∈ X, demand (r₀ i)

def Tight (r₀ : ι → Row β) (π : β → α) (Y : Finset ι) :=
  need r₀ Y + 1 = #(values r₀ π Y)

def Loose (r₀ : ι → Row β) (π : β → α) (X : Finset ι) :=
  ∀ Y ⊂ X, Y.Nonempty → need r₀ Y + 1 < #(values r₀ π Y)

theorem crush_loss (h : z ∈ D) (W : Row α) :
    #(D ∪ W) + 1 ≤ #D + #(W.image (crush D z)) ∨ Disjoint D W := by
  by_cases a : Disjoint D W
  · exact .inr a
  obtain ⟨x,b,c⟩ := not_disjoint_iff.mp a
  have v : insert z (W \ D) ⊆ W.image (crush D z) := by
    refine insert_subset (mem_image.mpr ⟨x,c,ite_eq_left b⟩) ?_
    intro u m
    obtain ⟨l,q⟩ := mem_sdiff.mp m
    exact mem_image.mpr ⟨u,l,ite_eq_right q⟩
  have k := card_le_card v
  rw [card_insert_of_notMem (show z ∉ W \ D from fun m => (mem_sdiff.mp m).2 h)] at k
  have d := card_sdiff_add_card_inter W D
  have e := card_union_add_card_inter D W
  rw [inter_comm W D] at d
  exact .inl (by omega)

theorem crush_away (d : Disjoint D W) : W.image (crush D z) = W := by
  calc
    _ = W.image id := image_congr (fun _ m => ite_eq_right (disjoint_left.mp d.symm m))
    _ = W := image_id

theorem crush_pair (h : z ∈ D) (l : #D = 2) (W : Row α) :
    #W ≤ #(W.image (crush D z)) + 1 := by
  rcases crush_loss h W with a | b
  · have c := card_le_card (show W ⊆ D ∪ W from subset_union_right)
    omega
  rw [crush_away b]
  omega

omit [DecidableEq β] in
theorem Tight.remaining (a : Tight r₀ π Y) (b : Y ⊆ X)
    (s : Spacious r₀ π X) (h : z ∈ values r₀ π Y) :
    Spacious r₀ (crush (values r₀ π Y) z ∘ π) (X \ Y) := by
  intro Z m l
  rw [values_comp]
  have v := m.trans sdiff_subset
  rcases crush_loss h (values r₀ π Z) with c | c
  · have d : Disjoint Y Z := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (m j)).2 i
    have e := s _ (union_subset b v) (l.mono subset_union_right)
    rw [sum_union d,values_union] at e
    unfold Tight need at a
    omega
  rw [crush_away c]
  exact s _ v l

omit [DecidableEq β] in
theorem Loose.remaining (a : Loose r₀ π X) (m : i₀ ∈ X) (h : z ∈ D) (l : #D = 2) :
    Spacious r₀ (crush D z ∘ π) (X.erase i₀) := by
  intro Z b k
  have f := a _ (Finset.ssubset_def.mpr ⟨b.trans (erase_subset _ _),
    fun w => notMem_erase i₀ X (b (w m))⟩) k
  rw [values_comp]
  have c := crush_pair h l (values r₀ π Z)
  unfold need at f
  omega

end Forests

end Representatives.Positions
