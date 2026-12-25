module

public import PositionCount
public import Mathlib.Combinatorics.Hall.Finite

/-! A short Hall argument. Match one incident unordered pair of rows to each row, suppressing parallel edges before matching. -/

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

theorem hall_balance {ι β : Type*} [DecidableEq β] (N : ι → Finset β) (X : Finset ι)
    (p : ∀ i ∈ X, 2 ≤ #(N i))
    (q : ∀ y ∈ X.biUnion N, #(X.filter fun i => y ∈ N i) ≤ 2) :
    #X ≤ #(X.biUnion N) := by
  let Y := X.biUnion N
  have a : ∀ i ∈ X, 2 ≤ #(Y.filter fun y => y ∈ N i) := by
    intro i d
    exact (p _ d).trans (card_le_card fun _ h => mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨_,d,h⟩,h⟩)
  have b := sum_le_sum a
  rw [count_relation X Y (fun i y => y ∈ N i)] at b
  have v := b.trans (sum_le_sum q)
  rw [sum_const,sum_const] at v
  change #X * 2 ≤ #(X.biUnion N) * 2 at v
  omega

def options (A : Family α) (t : Row α) := (t \ solo A t).image (uses A)

theorem mem_option : B ∈ options A t ↔ ∃ x ∈ t \ solo A t, uses A x = B := mem_image

theorem option_size (q : frequent A = ∅) (h : t ∈ A) (m : B ∈ options A t) :
    t ∈ B ∧ #B = 2 := by
  obtain ⟨x,l,rfl⟩ := mem_option.mp m
  exact ⟨mem_uses.mpr ⟨h,(mem_sdiff.mp l).1⟩,no_third q h l⟩

theorem two_options (o : Uniform A) (r : Reduced A) (q : frequent A = ∅) (h : t ∈ A) :
    2 ≤ #(options A t) := by
  have k : 3 ≤ #(t \ solo A t) := by
    rw [card_sdiff_of_subset (show solo A t ⊆ t from inter_subset_left),o.size _ h]
    have := r _ h
    omega
  by_contra ng
  have d : #(options A t) ≤ 1 := by omega
  obtain ⟨x,l⟩ := card_pos.mp (by omega : 0 < #(t \ solo A t))
  have b := no_third q h l
  obtain ⟨u,i,n⟩ := exists_mem_ne (by omega : 1 < #(uses A x)) t
  have v : t \ solo A t ⊆ t ∩ u := by
    intro y m
    have e := card_le_one.mp d _ (mem_image_of_mem _ l) _ (mem_image_of_mem _ m)
    exact mem_inter.mpr ⟨(mem_sdiff.mp m).1,(mem_uses.mp (e ▸ i : u ∈ uses A y)).2⟩
  have z : 3 ≤ 2 := k.trans ((card_le_card v).trans (o.apart _ h _ (mem_uses.mp i).1 n.symm))
  omega

theorem matched_options (o : Uniform A) (r : Reduced A) (q : frequent A = ∅) :
    ∃ f : {t // t ∈ A} → Family α, Function.Injective f ∧ ∀ t, f t ∈ options A t.val := by
  apply (all_card_le_biUnion_card_iff_existsInjective'
    (fun t : {t // t ∈ A} => options A t.val)).mp
  intro X
  refine hall_balance _ X (fun t _ => two_options o r q t.property) ?_
  intro B b
  obtain ⟨t,_,e⟩ := mem_biUnion.mp b
  have d := (option_size q t.property e).2
  apply le_trans _ d.le
  exact card_le_card_of_injOn Subtype.val
    (fun u m => (option_size q u.property (mem_filter.mp m).2).1)
    (fun _ _ _ _ h => Subtype.ext h)

end Representatives.Positions
