module

public import UniqueCopies
import all PrivateDirections

/-! Packing numbers add, and a maximum packing is maximum on every copy. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Equality
open Finset Submission
open scoped Classical
set_option autoImplicit false

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {F A B M H : Finset (Finset α)} {s t u v w p q : Finset α}
  {C N : Finset (Finset (β × α))} {r z : Finset (β × α)}
  {I : Finset β} {i j : β} {x : α} {l m n : ℕ}


theorem slice_packing (k : packing 4 N) (F : Finset (Finset α)) (i : β) :
    packing 4 (slice F N i) := by
  intro u a v b n
  have g := k _ (mem_slice.mp a).2 _ (mem_slice.mp b).2 (fun p => n (tag_inj i p))
  rw [tag_inter] at g
  exact g

theorem copies_packing (I : Finset β) (k : packing 4 M) : packing 4 (copies I M) := by
  intro u a v b n
  obtain ⟨i,_,x,p,rfl⟩ := mem_copies.mp a
  obtain ⟨j,_,y,q,rfl⟩ := mem_copies.mp b
  by_cases h : i = j
  · subst j
    rw [tag_inter]
    exact k _ p _ q (fun e => n (congrArg (tagged i) e))
  rw [tag_apart h]
  decide

theorem copies_sub (I : Finset β) (s : M ⊆ F) : copies I M ⊆ copies I F := by
  intro t h
  obtain ⟨_,i,_,l,rfl⟩ := mem_copies.mp h
  exact in_copies i (s l)

omit [DecidableEq α] in
theorem rows_live (s : ∀ t ∈ F, #t = 4) (i : u ∈ F) : u.Nonempty :=
  card_pos.mp (by rw [s _ i];decide)

structure Optimum (F M : Finset (Finset α)) : Prop where
  sub : M ⊆ F
  pk : packing 4 M
  maximum : ∀ N ⊆ F, packing 4 N → #N ≤ #M

theorem Optimum.tag_size (o : Optimum F M) (g : ∀ t ∈ F, #t = 4) (I : Finset β) :
    #(copies I M) = #I * #M := copies_count I (fun _ i => rows_live g (o.sub i))

theorem Optimum.copies_max (o : Optimum F M) (g : ∀ t ∈ F, #t = 4) (I : Finset β) :
    Optimum (copies I F) (copies I M) := by
  refine ⟨copies_sub I o.sub,copies_packing I o.pk,?_⟩
  intro N h k
  rw [←slice_count (fun _ => rows_live g) h,o.tag_size g I]
  have e := sum_le_sum (s := I) (fun i _ =>
    o.maximum _ (slice_sub F N i) (slice_packing k F i))
  simpa using e

theorem Optimum.slice_max (o : Optimum (copies I F) N) (g : ∀ t ∈ F, #t = 4)
    (a : i ∈ I) : Optimum F (slice F N i) := by
  obtain ⟨M,s,p,b⟩ := exists_packing F
  have h : Optimum F M := ⟨s,p,b⟩
  have l := h.copies_max g I
  have z := Nat.le_antisymm (l.maximum _ o.sub o.pk) (o.maximum _ l.sub l.pk)
  have f : ∀ j ∈ I, #(slice F N j) ≤ #M := fun j _ =>
    b _ (slice_sub F N j) (slice_packing o.pk F j)
  have c : ∑ j ∈ I, #(slice F N j) = ∑ _j ∈ I, #M := by
    rw [slice_count (fun _ => rows_live g) o.sub,z,h.tag_size g I]
    simp
  have e := (sum_eq_sum_iff_of_le f).mp c i a
  exact ⟨slice_sub _ _ _,slice_packing o.pk _ _,fun _ k r => (b _ k r).trans e.ge⟩

end PrivateCover.Equality
