module

public import ComponentWalk

/-! A terminal product can have a bad interval only at a single edge blocked at both ends. -/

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

theorem Interval.outside (o : Product F S P) (d : Interval F S P B I) :
    ∃ t ∈ B, ∃ i ∈ contacts S t, i ∉ I := by
  by_contra ng
  have a : vertices S B \ I = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro i m
    obtain ⟨l,y⟩ := mem_sdiff.mp m
    obtain ⟨t,c,q⟩ := mem_vertices.mp l
    exact ng ⟨t,c,i,q,y⟩
  have e := d.outer o
  rw [a,sum_empty] at e
  omega

theorem SparseDoubles.stuck (o : Product F S P) (s : Shield F S P)
    (h : SparseDoubles F S P) (a : Bad F S P B) :
    ∃ i j t u v, Switch F S P i j t u ∧ Switch F S P j i t v := by
  obtain ⟨I,d,k⟩ := a
  obtain ⟨t,m,i,b,n⟩ := d.outside o
  obtain ⟨u,l,r⟩ := k t m i b n
  obtain ⟨j,q,w,e,_,f⟩ := both_split o (d.rows m) b
  have p := (mem_contacts.mp b).1
  have g : Switch F S P i j t u := ⟨o,s,p,q,w.symm,d.rows m,e,f,l,r⟩
  have z : j ∉ I := by
    intro c
    obtain ⟨x,y,v,h',u',l₁,l₂,_⟩ := d.joins j c
    exact u' ((h.only g (d.rows y) l₁).trans (h.only g (d.rows h') l₂).symm)
  obtain ⟨v,x,y⟩ := k t m j g.edge z
  exact ⟨i,j,t,u,v,g,o,s,q,p,w,d.rows m,e.trans (pair_comm _ _),f.trans (union_comm _ _),x,y⟩

theorem Switch.outer_avoid (d : Switch F S P i j t u) (l : Switch F S P j i t v) :
    Avoid u v := by
  apply not_touch.mp
  intro a
  have k : i.1 ⊆ u \ v := fun _ h => mem_sdiff.mpr ⟨d.sub h,disjoint_left.mp l.no_other.symm h⟩
  have c := (card_le_card k).trans (a.one (d.prod.size _ (mem_lone.mp d.single).1.1))
  rw [(d.prod.single _ d.first).left] at c
  omega

theorem Switch.safe (d : Switch F S P i j t u) : Avoid t u ∧ Clear P t ∧ Clear P u :=
  ⟨not_touch.mp (fun h => d.clash (.inl h)),
   d.shield.clean d.prod (mem_both.mp d.double).1 d.edge,
   d.shield.clean d.prod (mem_lone.mp d.single).1 (sole_member d.single)⟩

end Representatives.Positions
