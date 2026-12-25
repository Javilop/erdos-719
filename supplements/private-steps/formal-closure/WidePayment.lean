module

public import Pending
import all PrivateDirections

/-! Budget for rank five and up. Only simultaneous exchanges on a wide pending target remain. -/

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

variable {P C : Row α → Row α}

structure Ask (Y : Scene k F M) (C : Row α → Row α) : Prop where
  budget : ∀ u ∈ singles k F M, #(C u) ≤ k - 3
  small : ∀ u ∈ singles k F M, ¬Large Y u → dirs Y u ⊆ C u
  edge : ∀ u v, TypeA Y u v → Y.tip v ∈ C u ∨ Y.tip u ∈ C v

theorem Scene.ask (Y : Scene k F M) (b : 5 ≤ k) : ∃ C, Ask Y C := by
  obtain ⟨O,l,_,r⟩ := orient (singles k F M) (TypeA Y) (fun _ _ x => x.symm)
    (k-3) Y.tip Y.base (fun _ e => by rw [Y.base_size e];omega)
    (fun _ _ _ _ _ x => x.in_base)
    (fun _ _ _ _ _ _ _ _ x y => x.tip_inj y)
  let C := fun u => if Large Y u then (O u).image Y.tip else dirs Y u
  refine ⟨C,?_,?_,?_⟩
  · intro u _
    unfold C
    split
    · exact card_image_le.trans (l _)
    next x => unfold Large at x; omega
  · intro u _ e
    rw [show C u = dirs Y u from ite_eq_right e]
  intro u v x
  by_cases a : Large Y u
  swap
  · left; rw [show C u = dirs Y u from ite_eq_right a]; exact x.direction
  by_cases d : Large Y v
  swap
  · right; rw [show C v = dirs Y v from ite_eq_right d]; exact x.symm.direction
  unfold C
  rw [ite_eq_left a,ite_eq_left d]
  exact (r _ x.1.left _ x.1.right x.1.ne x).imp
    (fun e => mem_image_of_mem _ e) (fun e => mem_image_of_mem _ e)

structure WideBill (Y : Scene k F M) (C : Row α → Row α) (A : Finset (Row α)) : Prop where
  faces : Faces k A
  bound : #A ≤ #M * (k - 1)
  rep : ∀ u ∈ M, Hits A u
  stock : ∀ t, Target F M t → ¬Hits A t → Provision k F M t
  clean : ∀ t, Target F M t → ¬Hits A t →
    ∀ u ∈ singles k F M, Own k M t u → gone u t ∉ C u

theorem Ask.pay (j : Ask Y C) : ∃ A, WideBill Y C A := by
  obtain ⟨B,h⟩ := Y.frame.rich_cover
  have pick (u) : ∃ V, u ∈ singles k F M → Cheap k u (Y.P u) (C u) V := by
    by_cases e : u ∈ singles k F M
    · obtain ⟨V,l⟩ := Y.frame.pay (mem_singles.mp e).1 (Y.good _ e).1 (j.budget _ e)
      exact ⟨V,fun _ => l⟩
    exact ⟨∅,fun x => False.elim (e x)⟩
  choose L g using pick
  let A := B ∪ (singles k F M).biUnion L
  have left : B ⊆ A := subset_union_left
  have right {u} (e : u ∈ singles k F M) : L u ⊆ A := (bundle_sub e).trans subset_union_right
  have miss {t} (a : ¬ Hits A t) {u} (e : u ∈ singles k F M) (o : Own k M t u) :=
    (g _ e).miss t o.2 (fun p => a (hit_mono p (right e)))
  refine ⟨A,faces_union h.faces (faces_bundle fun _ e => (g _ e).good),?_,?_,?_,?_⟩
  · have cost : #(rich k F M) + #(singles k F M) = #M :=
      card_sdiff_add_card_eq_card (filter_subset _ M)
    rw [←cost,Nat.add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add h.bound
      (bundle_bound fun _ e => (g _ e).bound))
  · intro u hu
    by_cases a : Sits k F M u
    · have e := mem_singles.mpr ⟨hu,a⟩
      exact hit_mono (g _ e).rep (right e)
    exact hit_mono (h.paid _ (mem_rich.mpr ⟨hu,a⟩)).rep left
  · intro t ht m
    refine ⟨?_,fun _ e f => h.supply ht (fun r => m (hit_mono r left)) e f⟩
    intro u o s
    have e := mem_singles.mpr ⟨o.1,s⟩
    exact ⟨_,(Y.good _ e).1,(miss m e o).1⟩
  intro t ht m u e o a
  exact (miss m e o).2 (by rw [(Y.frame.moveTarget ht o).2]; exact singleton_subset_iff.mpr a)

theorem Ask.unpaid (j : Ask Y C) (h : WideBill Y C A) (b : 5 ≤ k)
    (ht : Target F M t) (miss : ¬ Hits A t) : ∃ P, Pending Y t P ∧ Wide Y t P := by
  have clean := h.clean t ht miss
  have no : ¬ ∃ v, Special k F M t v := by
    rintro ⟨v,x⟩
    obtain ⟨r'⟩ := x.ticket Y
    exact clean _ r'.single r'.info.A.right (j.small _ r'.single (r'.no_large (by omega))
      (mem_dirs.mpr (.inr (.inr ⟨_,x,rfl⟩))))
  have run : Running k F M t := ⟨Y.frame,ht,h.stock t ht miss,no⟩
  have na : ¬ ∃ u v, Request k F M t u v true := by
    rintro ⟨u,v,x⟩
    obtain ⟨g,f⟩ := x.formA Y
    obtain ⟨_,m⟩ := x.named Y
    rcases j.edge _ _ g with d | d
    · exact clean _ g.1.left m.left (f.gone_eq.symm ▸ d)
    exact clean _ g.1.right m.right ((x.swap.formA Y).2.gone_eq.symm ▸ d)
  obtain ⟨P,r⟩ := run.choose Y na
  refine ⟨P,r,fun u v c => ?_⟩
  obtain ⟨a,m⟩ := r.named c
  apply Large.high _ b a
  by_contra ng
  exact clean _ a.1.left c.1 (m.gone_eq.symm ▸ j.small _ a.1.left ng a.direction)

def Covered (k : ℕ) (F M : Finset (Row α)) :=
  ∃ A, Faces k A ∧ #A ≤ #M * (k - 1) ∧ ∀ t ∈ F, Hits A t

theorem Scene.wide_cover (Y : Scene k F M) (b : 5 ≤ k) (s : Width Y) :
    Covered k F M := by
  obtain ⟨C,j⟩ := Y.ask b
  obtain ⟨A,h⟩ := j.pay
  refine ⟨A,h.faces,h.bound,fun t ht => ?_⟩
  by_cases a : t ∈ M
  · exact h.rep t a
  by_contra ng
  obtain ⟨P,g,l⟩ := j.unpaid h b ⟨ht,a⟩ ng
  exact s _ P g l

end PrivateCover.Full
