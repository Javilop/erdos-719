module

public import PositiveRadius
import all StarRestriction
import all PrivateDirections

/-! Radius two can be tested on one, two or three original positions. Freezing a hitting set of bad tests costs one extra triple per frozen position. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Submission
open Finset
open scoped Classical
set_option autoImplicit false

open Full

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M N I J D : Finset (Finset α)} {u v w p q : Finset α}


def meetsBad (k : ℕ) (F M D : Finset (Finset α)) :=
  ∀ I ⊆ M \ D, 1 ≤ #I → #I ≤ 3 → nearby k (induced k F M I) I

theorem restrict_nearby (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (mx : Maximum k F M) (test : nearby k F M) (hi : I ⊆ M) :
    nearby k (induced k F M I) I := by
  rw [induced_eq]
  intro N a b c d
  have act := active sub pk hi
  have ni := c _ act (packing_subset pk hi)
  have m := card_sdiff_add_card_eq_card hi
  have z : Disjoint N (M \ I) := disjoint_left.mpr fun _ e => outside size (a e)
  have q : N ∪ (M \ I) ⊆ F :=
    union_subset (fun _ hz => (mem_remaining.mp (a hz)).1) (Subset.trans sdiff_subset sub)
  have f := restore b (packing_subset pk (sdiff_subset (s := M) (t := I))) a
  have h : #M ≤ #(N ∪ (M \ I)) := by rw [card_union_of_disjoint z];omega
  have diff : M \ (N ∪ (M \ I)) ⊆ I \ N := by
    intro w e
    simp only [mem_sdiff,mem_union] at e ⊢
    grind only
  exact keep_positive size a (test _ q f
    (fun _ xr r => (mx _ xr r).trans h) ((card_le_card diff).trans d))

theorem choose_indices (mx : Maximum k F M)
    (a : N ⊆ F) (b : packing k N) (d : #(M \ N) ≤ 2) (h : u ∈ N) :
    ∃ I ⊆ M, 1 ≤ #I ∧ #I ≤ 3 ∧ M \ I ⊆ N ∧ u ∉ M \ I := by
  by_cases e : u ∈ M
  · refine ⟨insert u (M \ N),insert_subset e sdiff_subset,card_pos.mpr
      ⟨u,mem_insert_self _ _⟩,(card_insert_le _ _).trans (Nat.succ_le_succ d),?_,?_⟩
    · intro w hw
      obtain ⟨i,j⟩ := mem_sdiff.mp hw
      exact by_contra fun ng => j (mem_insert_of_mem (mem_sdiff.mpr ⟨i,ng⟩))
    exact fun z => (mem_sdiff.mp z).2 (mem_insert_self _ _)
  have n : ¬ M ⊆ N := fun g => e (eq_of_subset_of_card_le g (mx _ a b) ▸ h)
  obtain ⟨w,i,j⟩ := not_subset.mp n
  exact ⟨M \ N,sdiff_subset,card_pos.mpr ⟨w,mem_sdiff.mpr ⟨i,j⟩⟩,d.trans (by decide),
    fun _ x => by_contra fun ng =>
      (mem_sdiff.mp x).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp x).1,ng⟩),
    fun x => e (mem_sdiff.mp x).1⟩

theorem radius_iff (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (mx : Maximum k F M) : nearby k F M ↔ meetsBad k F M ∅ := by
  refine ⟨fun h _ s _ _ => restrict_nearby size sub pk mx h (s.trans sdiff_subset),?_⟩
  intro test N a b c d u h
  obtain ⟨I,hi,s,l,i,j⟩ := choose_indices mx a b d h
  have g := test I (by simpa using hi) s l
  rw [induced_eq] at g
  let R := M \ I
  have eq : #(N \ R) = #I := by
    have e := card_sdiff_add_card_eq_card hi
    have z := card_sdiff_add_card_eq_card i
    have f := c _ sub pk
    have m := mx _ a b
    unfold R
    omega
  have sub' : N \ R ⊆ remaining k F R := by
    intro v hv
    obtain ⟨v',n⟩ := mem_sdiff.mp hv
    exact mem_remaining.mpr ⟨a v',fun _ z => b _ v' _ (i z) (fun f => n (f.symm ▸ z))⟩
  have mx' : Maximum k (remaining k F R) (N \ R) :=
    fun _ x y => (maximum_remaining size sub pk mx hi _ x y).trans eq.ge
  have e : I \ (N \ R) ⊆ M \ N := by
    intro v hv
    obtain ⟨v',n⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨hi v',fun z => n (mem_sdiff.mpr
      ⟨z,fun r => (mem_sdiff.mp r).2 v'⟩)⟩
  obtain ⟨p,hp⟩ := g _ sub' (packing_subset b sdiff_subset) mx' ((card_le_card e).trans d)
    _ (mem_sdiff.mpr ⟨h,j⟩)
  have y := (private_remaining (I := N \ R) size j).mp hp
  rw [sdiff_union_of_subset i] at y
  exact ⟨p,y⟩

theorem meets_passes (size : ∀ u ∈ F, #u = k) (sub : M ⊆ F) (pk : packing k M)
    (mx : Maximum k F M) (h : meetsBad k F M D) (s : I ⊆ M \ D)
    (a : 1 ≤ #I) (b : #I ≤ 3) : passes k (induced k F M I) I := by
  have t := h I s a b
  have i := s.trans sdiff_subset
  rw [induced_eq] at t ⊢
  exact nearby_passes (active sub pk i) (packing_subset pk i)
    (maximum_remaining size sub pk mx i) t

/-- It suffices to hit every bad test on at most three positions. -/
theorem four_bad (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (maximum : ∀ R ⊆ F, packing 4 R → #R ≤ #M) (ds : D ⊆ M) (test : meetsBad 4 F M D) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ #C ≤ 3 * #M + #D ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t := by
  have pos : ∀ u ∈ M \ D, ∃ p, replacement 4 F M u p := by
    intro u hu
    have e := meets_passes size sub pk maximum test (singleton_subset_iff.mpr hu)
      (by simp) (by simp)
    rw [induced_eq] at e
    obtain ⟨p,hp⟩ := e.1 u (mem_singleton_self _)
    have i : ({u} : Finset (Finset α)) ⊆ M :=
      singleton_subset_iff.mpr (mem_sdiff.mp hu).1
    have g := (private_remaining (I := {u}) (R := M \ {u}) size (by simp : u ∉ M \ {u})).mp hp
    rw [return_active i] at g
    exact ⟨p,g⟩
  have s : triples 4 F M D := by
    intro u a v b w c x y z _ _ _
    have f := three_size x y z
    exact meets_passes size sub pk maximum test (sub_triple a b c) (by rw [f];decide) f.le
  obtain ⟨C,h,b,g⟩ := local_all (by decide : 3 ≤ 4) size sub pk maximum ds pos s
  exact ⟨C,fun a i => by have := h a i;omega,b,g⟩

end PrivateCover.Submission
