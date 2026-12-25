module

public import UniquePairs
import all PrivateDirections

/-! A mixed component has three positions. Both endpoints have degree one. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

variable [Nonempty α] {Y : Scene 4 F M}


theorem unique_A (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w)
    (z : TypeA Y u p) : p = v :=
  z.tip_inj x ((mixed o z y).1.symm.trans (mixed o x y).1)

theorem unique_B (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w)
    (z : TypeB Y u p) : p = w :=
  z.drop_inj y ((mixed o x z).2.trans (mixed o x y).2.symm)

theorem last_in_base (x : TypeA Y u v) :
    ∃ a ∈ Y.base u, a ≠ Y.tip v ∧ a ≠ Y.lost u v := by
  have n : ¬Y.base u ⊆ {Y.tip v,Y.lost u v} := fun g => by
    have d := card_le_card g
    rw [Y.base_size x.1.left,pair_size x.1.diff] at d
    omega
  obtain ⟨a,m,e⟩ := not_subset.mp n
  exact ⟨a,m,by simpa only [mem_insert,mem_singleton,not_or] using e⟩

theorem flip_A_base (x : TypeA Y u v) (m : a ∈ Y.base u)
    (i : a ≠ Y.tip v) (j : a ≠ Y.lost u v) : a ∈ Y.base v := by
  obtain ⟨b,d⟩ := Y.base_mem.mp m
  have z := (x.1.pivot.core b).mpr ⟨d,j⟩
  exact Y.base_mem.mpr ⟨(Y.move x.1.right).reverse.keep z i,by rw [x.2];exact d⟩

theorem no_B_after_A (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w)
    (z : TypeB Y v p) : False := by
  obtain ⟨a,r,i,j⟩ := last_in_base x
  obtain ⟨s,t⟩ := mixed o x y
  obtain ⟨s',t'⟩ := mixed o x.symm z
  have av := flip_A_base x r i j
  have au := (Y.base_mem.mp r).1
  have c := x.1.pivot.beyond
  have d : Y.lost v u ≠ Y.lost u v := fun eq => c (eq.symm ▸ x.1.pivot.within)
  have f : a ≠ Y.lost v u := fun eq => c (eq ▸ au)
  have e : w = p := Four.equal_of_three o.frame y.1.v_mem z.1.v_mem f j d
    ((y.holes r).mpr (by rw [s];exact i))
    (t ▸ (Y.move y.1.right).lost.1)
    ((y.holes x.1.in_base).mpr (by rw [s];exact x.1.diff.symm))
    ((z.holes av).mpr (by rw [s']; exact fun g => (Y.move x.1.left).fresh.2 (g ▸ au)))
    ((z.holes x.1.swap.in_base).mpr (by rw [s'];exact x.1.external.2))
    (t' ▸ (Y.move z.1.right).lost.1)
  exact x.tips (z.2.symm.trans ((congrArg Y.tip e.symm).trans y.2))

theorem mixed_marks (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w) :
    Y.drop u ∈ v ∧ Y.tip u ∈ v ∧ Y.drop w ∈ v := by
  have l := (Y.move x.1.right).reverse
  rw [(mixed o x y).2]
  exact ⟨x.2 ▸ l.fresh.1,l.keep x.1.pivot.bin x.tips.symm,
    l.keep x.1.move.fresh.1 (fun e => x.1.pivot.beyond
      (e.symm ▸ (Y.base_mem.mp x.in_base).1))⟩

theorem no_A_after_B (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w)
    (z : TypeA Y w p) : False := by
  obtain ⟨a,b,c⟩ := mixed_marks o x y
  obtain ⟨d,e,f⟩ := mixed_marks o z y.symm
  rw [y.2] at e
  have j := Y.move x.1.left
  have h : Y.drop u ≠ Y.tip u := fun i => j.fresh.2 (i ▸ j.lost.1)
  have l : Y.tip u ≠ Y.drop w := fun i => y.1.drop_out (i ▸ j.fresh.1)
  have r := Four.equal_of_three o.frame x.1.v_mem z.1.v_mem h y.drops.symm l
    a b c f e d
  exact y.drops (z.2.symm.trans ((congrArg Y.drop r.symm).trans x.2))

theorem mixed_left (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w)
    (e : Adj Y v p) : p = u := by
  by_contra ng
  rcases e.kind with z | z
  · exact e.ne.symm (unique_A o x y (double_A o x.symm z (Ne.symm ng)))
  exact no_B_after_A o x y z

theorem mixed_right (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w)
    (e : Adj Y w p) : p = u := by
  by_contra ng
  rcases e.kind with z | z
  · exact no_A_after_B o x y z
  exact e.ne.symm (unique_B o x y (double_B o y.symm z (Ne.symm ng)).1)

end PrivateCover.Full.Unique
