module

public import ComponentAfter

/-! Every old double at the second single disappears. Every new double must use a representative containing the unique new point at the first single. -/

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

theorem Switch.gone (d : Switch F S P i j t u) (a : v ∈ both F S P)
    (b : j ∈ contacts S v) : v ∉ both F (changed S i j t u) P := by
  intro l
  have f := (mem_both.mp a).1.rep d.prod b
  obtain ⟨x,m⟩ := card_pos.mp (by rw [(d.prod.single _ d.second).left];decide : 0 < #j.1)
  have e : revise j t ∈ changed S i j t u := mem_insert_of_mem (mem_insert_self _ _)
  have h := mark_contact d.product l e ⟨x,mem_inter.mpr ⟨m,f m⟩⟩
  obtain ⟨_,q,_,r,_⟩ := both_other d.product l h
  exact d.alone q r

theorem Switch.existing (d : Switch F S P i j t u)
    (a : v ∈ both F (changed S i j t u) P) (h : revise i u ∉ contacts (changed S i j t u) v) :
    v ∈ both F S P := by
  have b : ∀ k ∈ contacts (changed S i j t u) v, k ∈ S := by
    intro k l
    rcases mem_insert.mp (mem_contacts.mp l).1 with rfl | m
    · exact False.elim (h l)
    rcases mem_insert.mp m with rfl | p
    · obtain ⟨_,q,_,r,_⟩ := both_other d.product a l
      exact False.elim (d.alone q r)
    exact (mem_others.mp p).1
  obtain ⟨p,c⟩ := mem_both.mp a
  obtain ⟨k,g,n,e⟩ := card_eq_two.mp c
  have r : k ∈ contacts (changed S i j t u) v := by rw [e];simp
  have q : g ∈ contacts (changed S i j t u) v := by rw [e];simp
  exact (both_iff d.prod).mpr ⟨p.1,⟨k,b _ r,g,b _ q,(p.exactly d.product r q n).2⟩,p.2.2⟩

theorem Switch.extra (d : Switch F S P i j t u)
    (a : v ∈ both F (changed S i j t u) P) (b : v ∉ both F S P) :
    ∃ k ∈ S, ∃ x ∈ u \ owner i, x ∈ k.1 ∧ v = i.1 ∪ k.1 := by
  have h : revise i u ∈ contacts (changed S i j t u) v :=
    by_contra fun l => b (d.existing a l)
  obtain ⟨k,m,n,r,e⟩ := both_other d.product a h
  have w : k ∈ others S i j := by
    rcases mem_insert.mp ((mem_insert.mp m).resolve_left n) with q | q
    · subst k
      exact False.elim (d.alone (mem_insert_self _ _) (reciprocal_flip r))
    exact q
  obtain ⟨l,y,_⟩ := mem_others.mp w
  obtain ⟨x,f⟩ := r.2.1
  obtain ⟨g,kx⟩ := mem_inter.mp f
  refine ⟨_,l,x,mem_sdiff.mpr ⟨(mem_sdiff.mp g).1,?_⟩,kx,e⟩
  intro z
  have p := (mem_both.mp a).1
  have c := (mem_union.mp z).resolve_left (mem_sdiff.mp g).2
  exact b ((both_iff d.prod).mpr ⟨p.1,⟨i,d.first,k,l,
    ⟨y.symm,⟨x,mem_inter.mpr ⟨c,kx⟩⟩,r.2.2⟩,e⟩,p.2.2⟩)

end Representatives.Positions
