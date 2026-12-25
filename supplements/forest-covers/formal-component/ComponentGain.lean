module

public import ComponentStuck

/-! The remaining obstruction gives a packing with one extra row. A shielded product thus has an unconditional covering alternative at the two-point threshold. -/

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

theorem packing_three (a : Avoid t u) (b : Avoid t v) (c : Avoid u v) : Packing {t,u,v} := by
  intro r m s l n
  simp only [mem_insert,mem_singleton] at m l
  rcases m with rfl | rfl | rfl <;> rcases l with rfl | rfl | rfl <;>
    first | exact a | exact a.flip | exact b | exact b.flip | exact c | exact c.flip |
      exact False.elim (n rfl)

theorem Switch.trade (d : Switch F S P i j t u) (l : Switch F S P j i t v) :
    Trade F S P {i,j} ∅ {t,u,v} := by
  obtain ⟨a,b,c⟩ := d.safe
  obtain ⟨e,_,f⟩ := l.safe
  have g := d.outer_avoid l
  have m := (mem_both.mp d.double).1.1
  have r := (mem_lone.mp d.single).1.1
  have q := (mem_lone.mp l.single).1.1
  have s := d.prod.size _ m
  have k := d.prod.size _ r
  refine ⟨insert_subset d.first (singleton_subset_iff.mpr d.second),empty_subset _,
    by rw [card_pair_eq_two_iff.mpr d.diff,card_empty];decide,
    insert_subset m (insert_subset r (singleton_subset_iff.mpr q)),packing_three a e g,?_,?_,?_⟩
  · rw [card_pair_eq_two_iff.mpr d.diff,card_triple_eq_three_iff.mpr ⟨a.ne s,e.ne s,g.ne k⟩]
    rfl
  · intro h p z w y
    simp only [mem_insert,mem_singleton] at y
    rcases y with rfl | rfl | rfl
    · apply not_touch.mp
      intro x
      exact z (d.edges ▸ (mem_contacts.mpr ⟨p,x⟩ : h ∈ contacts S w))
    · exact (lone_local d.single).avoids _ p (fun x => z (mem_insert.mpr (.inl x)))
    exact (lone_local l.single).avoids _ p (fun x => z (mem_insert.mpr (.inr (mem_singleton.mpr x))))
  intro g h _
  obtain ⟨x,w⟩ := card_pos.mp (by rw [(d.prod.pair _ h).ends];decide : 0 < #g.2)
  refine ⟨x,w,?_⟩
  intro y z
  simp only [mem_insert,mem_singleton] at z
  rcases z with rfl | rfl | rfl
  · exact b _ h _ w
  · exact c _ h _ w
  exact f _ h _ w

theorem SparseDoubles.assign (o : Product F S P) (s : Shield F S P)
    (h : SparseDoubles F S P) (r : Stable F S P) : ∃ f, Assignment F S P ∅ f := by
  apply (interval_criterion o r).mpr
  intro B a
  obtain ⟨_,_,_,_,_,d,l⟩ := h.stuck o s a
  exact r _ _ _ (d.trade l)

theorem shield_assignment (o : Product F S P) (s : Shield F S P)
    (n : #S + #P = packingNumber F) :
    ∃ I k, Switches F P S I k ∧ k ≤ #F ∧ I.image Prod.fst = S.image Prod.fst ∧
      Product F I P ∧ #I = #S ∧ ∃ assign, Assignment F I P ∅ assign := by
  obtain ⟨I,m,h,p,q,k⟩ := stop_reachable o s
  obtain ⟨a,b,c⟩ := h.cost
  have l : #(both F S P) ≤ #F := card_filter_le _ _
  exact ⟨I,m,h,by omega,c,p,b,k.assign p q (maximum_stable p (by rw [b,n]))⟩

theorem shield_alternative (o : Product F S P) (s : Shield F S P) :
    FullOutcome F (#S + #P) := by
  obtain ⟨I,p,q,e,k⟩ := sparse_choice o s
  rw [←e]
  rcases stable_or_gain p with r | g
  · obtain ⟨_,a⟩ := k.assign p q r
    exact assigned_alternative p a
  exact .inl g

theorem shield_bound (o : Product F S P) (s : Shield F S P) (n : #S + #P = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F :=
  (shield_alternative o s).bound n

end Representatives.Positions
