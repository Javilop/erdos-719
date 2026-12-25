module

public import RoutingPaint
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! If no two owners could use the same word, every word would have degree at most two. The preceding symbol argument allows at most one owner of degree one. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Routing
open Finset
open scoped Classical
set_option autoImplicit false

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  {S I J K : Finset ι} {i j l : ι} {L : ι → Finset (Finset σ)}
  {V B : Finset (Finset σ)} {z w : Finset σ} {y : σ}
  {tag : ι → σ} {bad : ι → ι → Finset σ → Prop}
  {paint : ι → Finset σ → σ → Bool} {mark : ι → σ → Prop}

omit [DecidableEq ι] in
theorem sum_choices (I : Finset ι) (L : ι → Finset (Finset σ)) :
    ∑ i ∈ I, #(L i) = ∑ z ∈ words L I, #(I.filter fun i => z ∈ L i) := by
  calc
    _ = ∑ i ∈ I, ∑ z ∈ words L I, if z ∈ L i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      have sub : (words L I).filter (fun z => z ∈ L i) = L i := by
        ext z
        exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
          ⟨mem_words.mpr ⟨i,hi,h⟩,h⟩⟩
      rw [← sum_filter,sub,← card_eq_sum_ones]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [← sum_filter,← card_eq_sum_ones]

variable (r : Rules S L tag bad paint mark) (s : I ⊆ S) (h : Critical I L)
include r s

theorem rigid_upper (f : Rigid I L bad) (z : Finset σ) :
    #(I.filter fun i => z ∈ L i) ≤ 2 := by
  let J := I.filter fun i => z ∈ L i
  by_contra! no
  change 2 < #J at no
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt no)
  obtain ⟨j,hj,b⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i} : Finset ι) < #J by rw [card_singleton];omega)
  obtain ⟨l,hl,c⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset ι) < #J from card_le_two.trans_lt no)
  have ij : i ≠ j := fun e => b (mem_singleton.mpr e.symm)
  have il : i ≠ l := fun e => c (mem_insert.mpr (.inl e.symm))
  have jl : j ≠ l := fun e => c (mem_insert.mpr (.inr (mem_singleton.mpr e.symm)))
  obtain ⟨u,x⟩ := mem_filter.mp hi
  obtain ⟨v,y⟩ := mem_filter.mp hj
  obtain ⟨w,t⟩ := mem_filter.mp hl
  exact r.triangle _ (s u) _ (s v) _ (s w) ij il jl _ x y t
    (f _ u _ v ij _ x y) (f _ u _ w il _ x t) (f _ v _ w jl _ y t)

include h

theorem rigid_lower (f : Rigid I L bad) :
    #I*2 ≤ (∑ i ∈ I, #(L i)) + 1 := by
  let B := I.filter fun i => #(L i) = 1
  have cap : #B ≤ 1 := card_le_one.mpr fun i hi j hj => rigid_single r s h f
    (mem_filter.mp hi).1 (mem_filter.mp hj).1 (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have cmp (i) (hi : i ∈ I) : 2 ≤ #(L i) + if #(L i) = 1 then 1 else 0 := by
    have q := card_pos.mpr (r.live i (s hi))
    split <;> omega
  have a := sum_le_sum cmp
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,← sum_filter,← card_eq_sum_ones] at a
  change #I*2 ≤ (∑ i ∈ I, #(L i)) + #B at a
  omega

theorem critical_choice : ∃ f, Meets I L bad f := by
  by_cases a : Rigid I L bad
  · have b := rigid_lower r s h a
    have d := sum_le_sum (s := words L I) (fun z _ => rigid_upper r s a z)
    rw [← sum_choices,sum_const,Nat.nsmul_eq_mul] at d
    have x := h.small
    omega
  unfold Rigid at a
  push Not at a
  obtain ⟨i,hi,j,hj,d,z,p,q,e⟩ := a
  exact repair r s h hi hj d p q e

end PrivateCover.Routing
