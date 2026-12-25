module

public import ComponentSwitch

/-! The switch preserves all marks. Its second position has no reciprocal neighbor in the new product. -/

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

theorem revise_ne (o : Product F S P) (m : i ∈ S) (l : j ∈ S) (n : i ≠ j) :
    revise i t ≠ j ∧ revise i t ≠ revise j u := by
  obtain ⟨x,a⟩ := card_pos.mp (by rw [(o.single _ m).left];decide : 0 < #i.1)
  have f : i.1 ≠ j.1 := fun e => n (o.rep_unique m l a (e ▸ a))
  exact ⟨fun q => by have b := congrArg Prod.fst q; exact f b,fun q => by have b := congrArg Prod.fst q; exact f b⟩

theorem Switch.count (d : Switch F S P i j t u) : #(changed S i j t u) = #S := by
  have a : revise j t ∉ others S i j := by
    intro m
    obtain ⟨l,_,s⟩ := mem_others.mp m
    exact (revise_ne (t := t) (u := u) d.prod d.second l s.symm).1 rfl
  have b : revise i u ∉ insert (revise j t) (others S i j) := by
    intro m
    rcases mem_insert.mp m with h | h
    · exact (revise_ne d.prod d.first d.second d.diff).2 h
    obtain ⟨l,r,_⟩ := mem_others.mp h
    exact (revise_ne (t := u) (u := t) d.prod d.first l r.symm).1 rfl
  rw [changed,card_insert_of_notMem b,card_insert_of_notMem a,others,
    card_sdiff_of_subset (insert_subset d.first (singleton_subset_iff.mpr d.second)),
    card_pair_eq_two_iff.mpr d.diff]
  have c := card_le_card (insert_subset d.first (singleton_subset_iff.mpr d.second))
  rw [card_pair_eq_two_iff.mpr d.diff] at c
  omega

theorem Switch.after (d : Switch F S P i j t u) :
    Shield F (changed S i j t u) P := by
  intro k m
  rcases mem_insert.mp m with rfl | l
  · exact d.shield i d.first
  rcases mem_insert.mp l with rfl | r
  · exact d.shield j d.second
  exact d.shield _ (mem_others.mp r).1

theorem Switch.alone (d : Switch F S P i j t u) (m : k ∈ changed S i j t u) :
    ¬Reciprocal (revise j t) k := by
  rintro ⟨n,⟨x,a⟩,⟨y,b⟩⟩
  obtain ⟨h,l⟩ := mem_inter.mp a
  obtain ⟨v,w⟩ := mem_sdiff.mp h
  rw [d.row,mem_union] at v
  have r := v.resolve_right w
  rcases mem_insert.mp m with rfl | m
  · obtain ⟨c,e⟩ := mem_inter.mp b
    exact disjoint_left.mp d.no_other (mem_sdiff.mp c).1 e
  rcases mem_insert.mp m with rfl | m
  · exact n rfl
  obtain ⟨q,f,_⟩ := mem_others.mp m
  exact f (d.prod.rep_unique q d.first l r)

end Representatives.Positions
