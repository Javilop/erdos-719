module

public import LargeLists
import all PrivateDirections

/-! A missing fourth triple in a top would itself be private. -/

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

omit [Nonempty α] in
theorem triple_of_size (s : #t = 3) (g : a ∈ t) (h : b ∈ t) (j : c ∈ t)
    (l : a ≠ b) (m : a ≠ c) (n : b ≠ c) : t = {a,b,c} := by
  refine (eq_of_subset_of_card_le ?_ (by simp [s,l,m,n])).symm
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> assumption

theorem Frame.fourth (h : Frame k F M) (three : k = 3) (ht : Target F M t) (oi : Own k M t u)
    (x : Private k F M u p) (y : Private k F M u q) (n : gone u p ≠ gone u q)
    (i : gone u t ≠ gone u p) (j : gone u t ≠ gone u q)
    (e : gone t u = gone p u) : Private k F M u t := by
  have g := h.moveTarget ht oi
  have m := h.movePrivate oi.1 x
  have r := h.movePrivate oi.1 y
  have l := e.trans ((h.matching oi.1 x y).resolve_left n)
  rw [← e] at m
  rw [← l] at r
  have z := g.reverse.lock_tip m i
  have w := g.reverse.lock_tip r j
  have a : gone t u ≠ gone u p := fun d => g.lost.2 (d.symm ▸ m.lost.1)
  have b : gone t u ≠ gone u q := fun d => g.lost.2 (d.symm ▸ r.lost.1)
  have t3 := triple_of_size ((h.target_size ht).trans three) g.lost.1 z.lost.1 w.lost.1 a b n
  refine ⟨ht.1,ht.2,oi.2,fun v hv vu => not_touch.mp fun f => ?_⟩
  have ov : Own k M t v := ⟨hv,rev f⟩
  have k' := h.moveTarget ht ov
  have c : gone t v ∈ ({gone t u,gone u p,gone u q} : Row α) :=
    (show t ⊆ _ from t3.le) k'.lost.1
  simp only [mem_insert,mem_singleton] at c
  rcases c with d | d | d
  · exact vu (h.holes ht ov oi d)
  · exact disjoint_tests ((z.close_iff (h.private_size x) k').mpr (.inl d.symm))
      (x.2.2.2 _ hv vu)
  exact disjoint_tests ((w.close_iff (h.private_size y) k').mpr (.inl d.symm)) (y.2.2.2 _ hv vu)

theorem Frame.small_top_paid (h : Frame k F M) (three : k = 3) (a : u ∈ M)
    (x : Private k F M u p) (y : Private k F M u q) (n : gone u p ≠ gone u q)
    (two : ∀ z, Private k F M u z → z = p ∨ z = q) : Normal k F M u := by
  let L : Row α := {gone u p,gone u q}
  have s : L ⊆ u := by
    intro i hi
    rcases mem_insert.mp hi with rfl | g
    · exact (h.movePrivate a x).lost.1
    rw [mem_singleton.mp g]
    exact (h.movePrivate a y).lost.1
  have cost : #(buys u L) ≤ k - 1 := card_image_le.trans (by simp [L,n,three])
  refine ⟨buys u L,buy_sub s (h.rep_size a),cost,buy_rep (by simp [L]),?_,?_,
    fun z => False.elim (n (z.same x y))⟩
  · intro t ht oi miss
    have v := (h.moveTarget ht oi).reverse
    have no : gone u t ∉ L := fun e => miss (v.hit (buy_present e))
    have i : gone u t ≠ gone u p := fun e => no (by rw [e];simp [L])
    have j : gone u t ≠ gone u q := fun e => no (by rw [e];simp [L])
    have e : gone t u ≠ gone p u := by
      intro b
      rcases two t (h.fourth three ht oi x y n i j b) with rfl | rfl
      · exact i rfl
      exact j rfl
    have f : gone t u ≠ gone q u := fun l =>
      e (l.trans ((h.matching a x y).resolve_left n).symm)
    exact .inr ⟨_,_,⟨x,not_touch.mp (fun l =>
        ((h.near_slot ht oi x).mp l).elim i.symm e.symm)⟩,
      ⟨y,not_touch.mp (fun l => ((h.near_slot ht oi y).mp l).elim j.symm f.symm)⟩,
      fun g => n (g ▸ rfl)⟩
  intro _ z _ hz _ _ _
  apply buy_present
  rcases two z hz with rfl | rfl <;> simp [L]

theorem Frame.hard_twin (h : Frame k F M) (f : u ∈ hard k F M) : Twin k F M u := by
  obtain ⟨p,q,x,y,n,two⟩ := h.hard_two f
  obtain ⟨a,b⟩ := mem_hard.mp f
  refine ⟨_,_,x,y,n,?_,two⟩
  by_contra ng
  by_cases d : 4 ≤ k
  · exact b (h.top_paid (mem_rich.mp a).1 d x y ng)
  exact b (h.small_top_paid (by have := h.rank;omega) (mem_rich.mp a).1 x y ng two)

end PrivateCover.Full
