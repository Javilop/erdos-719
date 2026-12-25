module

public import ForestStep

/-! The ordered test of Section 18. Choose a prefix of minimum weight among all prefixes of surviving rows. For any row containing it those prefix points must be among its smallest. -/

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

namespace Forests

variable {weight : α → ℕ}

def Earliest (weight : α → ℕ) (H t : Row α) :=
  ∀ x ∈ H, ∀ y ∈ t \ H, weight x ≤ weight y

def firstLink (F : Family α) (weight : α → ℕ) (H : Row α) :=
  link (F.filter (Earliest weight H)) H

def OrderedTest (n : ℕ) (F : Family α) (weight : α → ℕ) :=
  ∀ H, #H = n → (firstLink F weight H).Nonempty → Apex (firstLink F weight H)

theorem minimum_prefix (o : Sets (n + 3) B) (h : B.Nonempty) (weight : α → ℕ) :
    ∃ H, #H = n ∧ (link B H).Nonempty ∧ ∀ t ∈ B, H ⊆ t → Earliest weight H t := by
  let Q : ℕ → Prop := fun k =>
    ∃ t ∈ B, ∃ H ⊆ t, #H = n ∧ (∑ x ∈ H, weight x) = k
  have a : ∃ k, Q k := by
    obtain ⟨t,m⟩ := h
    obtain ⟨H,d,q⟩ := exists_subset_card_eq (show n ≤ #t by rw [o _ m];omega)
    exact ⟨_,t,m,H,d,q,rfl⟩
  obtain ⟨u,i,H,d,e,v⟩ := Nat.find_spec a
  refine ⟨H,e,link_nonempty i d,?_⟩
  intro t l s x j y b
  obtain ⟨m,r⟩ := mem_sdiff.mp b
  have z : y ∉ H.erase x := fun f => r (mem_erase.mp f).2
  have k : #(insert y (H.erase x)) = n := by
    rw [card_insert_of_notMem z,card_erase_add_one j,e]
  have g := Nat.find_min' a (show Q (∑ w ∈ insert y (H.erase x), weight w) from
    ⟨_,l,_,insert_subset m ((erase_subset _ _).trans s),k,rfl⟩)
  rw [sum_insert z,←v,←sum_erase_add _ _ j] at g
  omega

theorem OrderedTest.prefix (h : OrderedTest n F weight) (o : Sets (n + 3) F) : PrefixLinks n F := by
  intro B b m
  obtain ⟨H,d,e,v⟩ := minimum_prefix (n := n) (B := B) (fun _ z => o _ (b z)) m weight
  have q : link B H ⊆ firstLink F weight H := by
    intro t l
    obtain ⟨u,i,s,rfl⟩ := mem_link.mp l
    exact link_row (mem_filter.mpr ⟨b i,v u i s⟩) s
  exact ⟨H,d,e,(h H d (e.mono q)).shrink q⟩

theorem ordered_bound (u : TriplePrinciple α) (o : Sets (n + 3) F)
    (h : OrderedTest n F weight) : Joint (n + 2) F :=
  prefix_bound u o (h.prefix o)

end Forests

end Representatives.Positions
