module

public import FourAugment
public import WidePayment
import all PrivateDirections

/-! The unpaired representative is rigid across two pending targets at the same vertex. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Four
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 4 F M} {P : Row α → Row α}

variable {E : Duo Y t P}


structure Trace (Y : Scene 4 F M) (u v q p : Row α) : Prop where
  mem : p ∈ M
  first : Y.lost u q ∈ p
  second : Y.drop u ∈ p
  third : Y.drop q ∈ p
  extra : Y.drop v ∈ p
  outside : ∀ i ∈ p, i ≠ Y.drop q → i ∉ u → i = Y.drop v

theorem Trace.identify (m : Trace Y u v q p) (n : Trace Y u w q r)
    (x : TypeB Y u v) (y : TypeB Y u w) (a : TypeB Y u q) (e : v ≠ q) : v = w := by
  have g : Y.lost u q ≠ Y.drop q := fun i =>
    a.drop_out (i ▸ a.1.pivot.within)
  have f := equal_of_three Y.frame m.mem n.mem a.1.pivot.ad.symm g a.drops.symm
    m.first m.second m.third n.first n.second n.third
  exact x.drop_inj y (n.outside _ (f ▸ m.extra) (x.forced a e).1 x.drop_out)

theorem trace_of_witness {G : Aux Y t P} (g : G.Witness p) :
    Trace Y G.pair.left G.pair.right G.row p := by
  have o := lonely_own g.1
  have m := Y.frame.moveTarget G.pair.pending.target o
  have z := G.pair.other_hole g.1
  simp only [Duo.holes,mem_insert,mem_singleton,not_or] at z
  refine ⟨o.1,m.keep G.dir_ok.1 g.2.2.2.2.symm,?_,?_,?_,?_⟩
  · rw [G.pair.dropL]
    exact m.keep G.pair.two.lost.1 (Ne.symm z.2)
  · exact (show G.last ∈ p from g.2.1 ▸ m.fresh.1)
  · rw [G.pair.dropR]
    exact m.keep G.pair.one.lost.1 (Ne.symm z.1)
  intro i hi a d
  rw [G.pair.dropR]
  exact G.pair.one.identify ((m.mem.mp hi).resolve_left (fun e => a (e.trans g.2.1))).1 d

def Needed (Y : Scene 4 F M) (u v : Row α) :=
  ∃ t P, Pending Y t P ∧ Big Y t P ∧ Clash 4 M t P u v

theorem Needed.adj (e : Needed Y u v) : TypeB Y u v := by
  obtain ⟨_,_,p,_,x⟩ := e
  exact (p.named x).1

theorem Needed.large (e : Needed Y u v) : Large Y u := by
  obtain ⟨_,_,_,b,x⟩ := e
  exact b u v x

theorem Needed.swap (e : Needed Y u v) : Needed Y v u := by
  obtain ⟨t,P,p,b,x⟩ := e
  exact ⟨t,P,p,b,x.swap⟩

theorem Needed.trace (e : Needed Y u v) (a : TypeB Y u q)
    (d : Y.lost u q ≠ Y.lost u v) : ∃ p, Trace Y u v q p := by
  obtain ⟨t,P,p,b,x⟩ := e
  let D : Duo Y t P := ⟨u,v,p,x⟩
  let G : Aux Y t P := ⟨D,q,a,fun h => d (h.trans D.lostL.symm)⟩
  obtain ⟨z,g⟩ := G.blocked (sole b G.pair)
  exact ⟨z,trace_of_witness g⟩

theorem Needed.same (e : Needed Y u v) (f : Needed Y u w) (a : TypeB Y u q)
    (d : Y.lost u q ≠ Y.lost u v) (m : Y.lost u w = Y.lost u v) : w = v := by
  obtain ⟨p,h⟩ := e.trace a d
  obtain ⟨r,j⟩ := f.trace a (fun x => d (x.trans m))
  exact (h.identify j e.adj f.adj a (fun l => d (congrArg (Y.lost u) l.symm))).symm

theorem Needed.mixed (e : Needed Y u v) (a : TypeA Y u w) (d : Y.lost u v ≠ Y.tip w) :
    (∀ p, TypeA Y u p → p = w) ∧ (∀ p, TypeB Y u p → p = v) ∧
      ∃ q, ∀ p, TypeB Y v p → p = u ∨ p = q := by
  obtain ⟨t,P,p,b,x⟩ := e
  let D : Duo Y t P := ⟨u,v,p,x⟩
  have s : Oblique D w := ⟨a,fun h => d (D.lostL.trans h)⟩
  exact ⟨fun _ => s.onlyA b,fun _ => s.left b,s.range b⟩

theorem Needed.bound (e : Needed Y u v) (none : ¬∃ w, TypeA Y u w) :
    ∃ q, ∀ w, Needed Y u w → w = v ∨ w = q := by
  by_cases h : ∃ r, TypeA Y v r ∧ Y.lost v u ≠ Y.tip r
  · obtain ⟨r,a,d⟩ := h
    obtain ⟨q,g⟩ := (e.swap.mixed a d).2.2
    exact ⟨q,fun w j => g w j.adj⟩
  obtain ⟨t,P,p,b,x⟩ := e
  let D : Duo Y t P := ⟨u,v,p,x⟩
  have i : HighB Y D.left := another (E := D) (b _ _ x)
    (fun z => none ⟨_,z.choose_spec.arm⟩)
  have j : HighB Y D.right := by
    apply another (E := D.other) (b _ _ D.other.clash)
    rintro ⟨r,a,d⟩
    exact h ⟨r,a,fun l => d (D.lostR.symm.trans l)⟩
  obtain ⟨G,y⟩ := aux_exists i
  have a : TypeB Y u G.row := by have l := G.neighbour;rw [y] at l;exact l
  have d : Y.lost u G.row ≠ D.bL := by have l := G.diff;rw [y] at l;exact l
  have l : #D.toll ≤ 1 := by
    have := D.both
    have := toll_positive (E := D.other) b j
    have := p.count
    omega
  refine ⟨G.row,fun w z => ?_⟩
  by_cases m : Y.lost u w = D.bL
  · have e' : Needed Y u v := ⟨t,P,p,b,x⟩
    exact .inl (e'.same z a (fun f => d (f.trans D.lostL)) (m.trans D.lostL.symm))
  exact .inr (unique_other (E := D) b l z.adj a m d)

end PrivateCover.Full.Four
