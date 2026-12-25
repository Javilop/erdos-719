module

public import Directions
import all PrivateDirections

/-! A large vertex incident to a B edge in rank at least five sees only B edges. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

variable [Nonempty α]

variable {Y : Scene k F M}

theorem Large.edges (g : Large Y u) (b : 4 ≤ k) (i : a ∈ dirs Y u) :
    (∃ v, TypeA Y u v ∧ a = Y.tip v) ∨ ∃ v, TypeB Y u v ∧ a = Y.lost u v := by
  rcases mem_dirs.mp i with l | l | ⟨_,x,_⟩
  · exact .inl l
  · exact .inr l
  exact False.elim ((Classical.choice (x.ticket Y)).no_large b g)

theorem TypeA.other_B (z : TypeA Y u p) (x : TypeB Y u v) (y : TypeB Y u w)
    (i : Y.lost u v ≠ Y.tip p) (j : Y.lost u w ≠ Y.tip p) : v = w :=
  x.drop_inj y ((z.diff_mixed x i).2.1.trans (z.diff_mixed y j).2.1.symm)

theorem TypeA.either (z : TypeA Y u p) (x : TypeB Y u v) (y : TypeB Y u w)
    (e : Y.lost u v ≠ Y.lost u w) : Y.tip p = Y.lost u v ∨ Y.tip p = Y.lost u w := by
  by_cases a : Y.lost u v = Y.tip p
  · exact .inl a.symm
  exact .inr (by_contra fun ng =>
    e (congrArg (Y.lost u) (z.other_B x y a (Ne.symm ng))))

theorem Large.one_B (g : Large Y u) (b : 5 ≤ k)
    (z : TypeA Y u p) (x : TypeB Y u v) (y : TypeB Y u w) :
    Y.lost u v = Y.lost u w := by
  by_contra ng
  have two := z.either x y ng
  have sub : dirs Y u ⊆ {Y.lost u v,Y.lost u w} := by
    intro i hi
    simp only [mem_insert,mem_singleton]
    rcases g.edges (by omega) hi with ⟨_,l,rfl⟩ | ⟨j,l,rfl⟩
    · exact l.either x y ng
    by_cases c : Y.lost u j = Y.tip p
    · exact c.symm ▸ two
    rcases two with d | d
    · exact .inr (congrArg (Y.lost u) (z.other_B l y c (fun f => ng (d.symm.trans f.symm))))
    exact .inl (congrArg (Y.lost u) (z.other_B l x c (fun f => ng (f.trans d))))
  have m := card_le_card sub
  rw [card_insert_of_notMem (by simpa using ng : Y.lost u v ∉ ({Y.lost u w} : Row α)),
    card_singleton] at m
  unfold Large at g
  omega

theorem Large.pure (g : Large Y u) (b : 5 ≤ k)
    (x : TypeB Y u v) (z : TypeA Y u p) : False := by
  let L := (dirs Y u).erase (Y.lost u v)
  have pick (i : α) : ∃ w, i ∈ L → TypeA Y u w ∧ i = Y.tip w := by
    by_cases e : i ∈ L
    · obtain ⟨d,a⟩ := mem_erase.mp e
      rcases g.edges (by omega) a with ⟨w,j,l⟩ | ⟨w,j,l⟩
      · exact ⟨w,fun _ => ⟨j,l⟩⟩
      exact False.elim (d (l.trans (g.one_B b z j x)))
    exact ⟨∅,fun f => False.elim (e f)⟩
  choose q h using pick
  have diff {i} (a : i ∈ L) : CaseThree Y u (q i) v :=
    (h _ a).1.diff_mixed x (fun e => (mem_erase.mp a).1 ((h _ a).2.trans e.symm))
  have maps : Set.MapsTo (fun i => Y.lost u (q i)) L (Y.base u \ dirs Y u : Row α) := by
    intro i a
    refine mem_sdiff.mpr ⟨(h _ a).1.1.in_base,fun l => ?_⟩
    rcases g.edges (by omega) l with ⟨_,j,y⟩ | ⟨_,j,y⟩
    · exact j.distinct (h _ a).1 y.symm
    exact (diff a).1 ((g.one_B b z x j).trans y.symm)
  have inj : Set.InjOn (fun i => Y.lost u (q i)) L := by
    intro i hi j hj eq
    have d := (h i hi).1.1.names_inj (h j hj).1.1 eq
      ((diff hi).2.1.symm.trans (diff hj).2.1)
    exact (h _ hi).2.trans ((congrArg Y.tip d).trans (h _ hj).2.symm)
  have r := card_le_card_of_injOn _ maps inj
  have y := Y.base_size x.1.left
  have d := card_sdiff_add_card_eq_card (show dirs Y u ⊆ Y.base u from filter_subset _ _)
  have m := card_erase_add_one x.direction
  unfold Large at g
  unfold L at r
  omega

theorem Large.high (g : Large Y u) (b : 5 ≤ k) (x : TypeB Y u v) : HighB Y u := by
  have sub : dirs Y u ⊆ bdirs Y u := by
    intro i e
    rcases g.edges (by omega) e with ⟨_,l,_⟩ | l
    · exact False.elim (g.pure b x l)
    exact mem_bdirs.mpr l
  exact lt_of_lt_of_le g (card_le_card sub)

end PrivateCover.Full
