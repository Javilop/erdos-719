module

public import UniqueOffers
import all PrivateDirections

/-! Canonical coordinates for small components. The central row uses masks 1, 4, 8, 16. Its private row uses 2 in place of 1. -/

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

open _root_.PrivateCover.Full.Finite

variable {X : Chart α} {T : Board} {L W V : List ℕ} {a₁ a₂ m₁ m₂ b₁ j₁ j₂ : ℕ}

variable {Y : Scene 4 F M} {D' : Sheet} {G H' : Pose} {j' : Slot} {i' : Entry α}

variable [Nonempty α]


theorem coordinates {L : List α} (g : u ∈ singles 4 F M) (x : a ∈ Y.base u)
    (y : b ∈ Y.base u) (z : c ∈ Y.base u) (p : a ≠ b) (q : a ≠ c) (r : b ≠ c)
    (n : L.Nodup) (e : ∀ i ∈ L, i ∉ u ∧ i ≠ Y.tip u) :
    ∃ X : Chart α, Hub Y X u 29 ∧ Point X a 4 ∧ Point X b 8 ∧ Point X c 16 ∧
      Named X L (sequence 5 L.length) := by
  have h : Roles u (Y.drop u) (Y.tip u) [a,b,c] L := by
    refine ⟨by simp [p,q,r],n,?_,e⟩
    intro w i
    apply Y.base_mem.mp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl | rfl | rfl <;> assumption
  have k : Roles u (Y.drop u) (Y.tip u) [] [] :=
    ⟨by simp,by simp,by simp,by simp⟩
  have d := Y.move g
  obtain ⟨X,V,W,i,j,l⟩ := h.place k d.lost.1 d.fresh.2
  have e : V = [] := List.mem_singleton.mp (show V ∈ [[]] from i)
  subst V
  have v := l.hub g
  rw [show mainMask [a,b,c].length [] = 29 from (by change mainMask 3 [] = 29; decide +kernel)] at v
  exact ⟨X,v,l.left.head,l.left.next,l.left.last,l.right⟩

theorem remaining_two (g : u ∈ singles 4 F M) (x : a ∈ Y.base u) :
    ∃ b ∈ Y.base u, ∃ c ∈ Y.base u, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h := card_erase_add_one x
  rw [Y.base_size g] at h
  obtain ⟨b,c,n,e⟩ := card_eq_two.mp (show #((Y.base u).erase a) = 2 by omega)
  obtain ⟨p,q⟩ := mem_erase.mp (show b ∈ (Y.base u).erase a by rw [e];simp)
  obtain ⟨r,s⟩ := mem_erase.mp (show c ∈ (Y.base u).erase a by rw [e];simp)
  exact ⟨b,q,c,s,p.symm,r.symm,n⟩

theorem centred (h : Hub Y X u 29) (a : Legal X D'.support) (b : Base 4 F M X D'.board)
    (e : D'.board.additional = []) (c : Finite.Pool 4 F M X D'.board D'.extra) :
    Trusted Y X D' := by
  have k := Y.frame.rep_size (mem_singles.mp h.mem).1
  refine ⟨chart_empty h.rep (k.trans (by decide +kernel)),a,b,?_⟩
  intro i j
  rcases List.mem_append.mp j with l | l
  · exact b.initial (by simp [e]) i l
  exact c i l

omit [Nonempty α] in
theorem board_two {C E : Finite.Card} (h : Frame 4 F M)
    (x : Correct 4 F M X C) (y : Correct 4 F M X E) : Base 4 F M X ⟨[C,E],[]⟩ := by
  refine ⟨h,?_,fun _ e => False.elim (List.not_mem_nil e)⟩
  intro z i
  change z ∈ [C,E] at i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl <;> assumption

theorem from_single (o : Opt F M) (i : u ∈ M) : HasDeal Y {u} := by
  have j := mem_singles.mpr ⟨i,o.sits i⟩
  have d : 0 < #(Y.base u) := by rw [Y.base_size j]; decide
  obtain ⟨a,x⟩ := card_pos.mp d
  obtain ⟨b,y,c,z,p,q,r⟩ := remaining_two j x
  obtain ⟨X,h,_,_,_,_⟩ := coordinates (L := []) j x y z p q r (by simp) (by simp)
  have f : Base 4 F M X isoBoard := by
    refine ⟨Y.frame,?_,fun _ e => False.elim (List.not_mem_nil e)⟩
    intro w g
    rw [List.mem_singleton.mp g]
    exact h.central
  have k : group X single1 = {u} := by
    change space X [29] = _
    simp [space,h.rep.2]
  rw [←k]
  exact one_deal (centred h (h.rep.1.xor h.tip.legal) f rfl (by intro i e;cases e))

end PrivateCover.Full.Unique
