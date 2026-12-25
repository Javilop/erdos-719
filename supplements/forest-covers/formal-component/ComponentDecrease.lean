module

public import ComponentChange

/-! The count of active double rows decreases if the second position was incident to two. This potential needs no ordering of paths or choice of orientations. -/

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

theorem Switch.unique_extra (d : Switch F S P i j t u) :
    #(both F (changed S i j t u) P \ both F S P) ≤ 1 := by
  apply card_le_one.mpr
  intro v m w l
  obtain ⟨k,c,x,a,h,r⟩ := d.extra (mem_sdiff.mp m).1 (mem_sdiff.mp m).2
  obtain ⟨g,e,y,b,q,s⟩ := d.extra (mem_sdiff.mp l).1 (mem_sdiff.mp l).2
  have p := (mem_contacts.mp (sole_member d.single)).2
  have f := card_le_one.mp (p.one (d.prod.size _ (mem_lone.mp d.single).1.1)) _ a _ b
  rw [r,s,d.prod.rep_unique c e h (f.symm ▸ q)]

theorem Switch.decrease (d : Switch F S P i j t u)
    (m : v ∈ both F S P) (l : j ∈ contacts S v) (n : v ≠ t) :
    #(both F (changed S i j t u) P) < #(both F S P) := by
  let Y := both F (changed S i j t u) P
  let X := both F S P
  have k : {v,t} ⊆ X \ Y :=
    insert_subset (mem_sdiff.mpr ⟨m,d.gone m l⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨d.double,d.gone d.double d.edge⟩))
  have a := card_le_card k
  rw [card_pair_eq_two_iff.mpr n] at a
  have b : #(Y \ X) ≤ 1 := d.unique_extra
  have c := card_sdiff_add_card_inter X Y
  have e := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at e
  change #Y < #X
  omega

def Shorter (F : Family α) (S P I : Parts α) :=
  ∃ i j t u v, Switch F S P i j t u ∧ v ∈ both F S P ∧ j ∈ contacts S v ∧
    v ≠ t ∧ I = changed S i j t u

def SparseDoubles (F : Family α) (S P : Parts α) := ∀ I, ¬Shorter F S P I

theorem SparseDoubles.only (h : SparseDoubles F S P) (d : Switch F S P i j t u)
    (m : v ∈ both F S P) (l : j ∈ contacts S v) : v = t :=
  by_contra fun n => h _ ⟨i,j,t,u,v,d,m,l,n,rfl⟩

theorem Switch.same_marks (d : Switch F S P i j t u) :
    (changed S i j t u).image Prod.fst = S.image Prod.fst := by
  ext p
  simp only [changed,image_insert,mem_insert,revise,mem_image]
  constructor
  · rintro (rfl | rfl | ⟨k,h,rfl⟩)
    · exact ⟨i,d.first,rfl⟩
    · exact ⟨j,d.second,rfl⟩
    exact ⟨k,(mem_others.mp h).1,rfl⟩
  rintro ⟨k,h,rfl⟩
  by_cases a : k = i
  · exact .inl (congrArg Prod.fst a)
  by_cases b : k = j
  · exact .inr (.inl (congrArg Prod.fst b))
  exact .inr (.inr ⟨k,mem_others.mpr ⟨h,a,b⟩,rfl⟩)

theorem Shorter.data (d : Shorter F S P I) :
    Product F I P ∧ Shield F I P ∧ #I = #S ∧ I.image Prod.fst = S.image Prod.fst ∧
      #(both F I P) < #(both F S P) := by
  obtain ⟨_,_,_,_,_,h,a,b,n,rfl⟩ := d
  exact ⟨h.product,h.after,h.count,h.same_marks,h.decrease a b n⟩

end Representatives.Positions
