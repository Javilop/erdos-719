module

public import CyclePacking
import all PrivateDirections

/-! An option-only packing has a unique opposite option at each position. The packing of connectors has no private replacement at any position. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Cycle
open Finset Submission Full
open scoped Classical
set_option autoImplicit false

variable {n : ℕ}

variable {i j k : Ix n} {a b : Bool} {v w : Vertex n} {t u r : Cell n} {M N : System n}
  {x y : Pick}


theorem unique_touch (h : replacement 4 (family n) M t u) {v : Cell n} (l : v ∈ M)
    (k : Touch 4 u v) : v = t := by
  by_contra ng
  exact disjoint_tests k (h.2.2.2 v l ng)

theorem one_owner (h : replacement 4 (family n) M t u) (l : r ∈ M) {w : Cell n} (l' : w ∈ M)
    (k : Touch 4 u r) (k' : Touch 4 u w) : r = w :=
  (unique_touch h l k).trans (unique_touch h l' k').symm

theorem no_link (f : Ix n → Bool) (t : Cell n) (i : Ix n) :
    ¬replacement 4 (family n) (options f) t (row i none) := by
  intro h
  have e := one_owner h (chosen_mem _ i) (chosen_mem _ (next i)) (same_pos i _ _)
    (contacts.mpr (.inr (.inl ⟨rfl,by simp,rfl⟩)))
  exact (cycle_distinct i).2.1 (row_inj e).1.symm

theorem no_private (n : ℕ) (t : Cell n) (u : Cell n) :
    ¬replacement 4 (family n) (links n) t u := by
  intro h
  obtain ⟨i,x,rfl⟩ := mem_family.mp h.1
  cases x with
  | none => exact h.2.1 (chosen_mem _ i)
  | some b =>
    have e := one_owner h (chosen_mem _ i) (chosen_mem _ (prev i))
      (same_pos i _ _) (next_pos i b)
    exact (cycle_distinct i).1 (row_inj e).1.symm

theorem opposite (f : Ix n → Bool) (i : Ix n) :
    replacement 4 (family n) (options f) (row i (some (f i))) (row i (some (!f i))) := by
  refine ⟨member _ _,?_,same_pos _ _ _,?_⟩
  · intro j
    have e : some (f i) = some (!f i) := in_chosen.mp j
    cases t : f i <;> simp [t] at e
  intro v l k
  obtain ⟨j,rfl⟩ := mem_chosen.mp l
  apply not_touch.mp
  intro h
  have e : i = j := by simpa only [alt_contacts,reduceCtorEq,and_false,or_false] using h
  exact k (by rw [e])

theorem singleton (f : Ix n → Bool) (t : Cell n) (a : t ∈ options f) :
    ∃! u, replacement 4 (family n) (options f) t u := by
  obtain ⟨i,rfl⟩ := mem_chosen.mp a
  refine ⟨_,opposite f i,?_⟩
  intro u h
  obtain ⟨j,x,rfl⟩ := mem_family.mp h.1
  cases x with
  | none => exact False.elim (no_link f _ j h)
  | some b =>
    have e : i = j := by simpa only [alt_contacts,reduceCtorEq,and_false,or_false] using
      (show Touch 4 (row i (some (f i))) (row j (some b)) from h.2.2.1)
    subst j
    have k : f i ≠ b := fun g => h.2.1 (in_chosen.mpr (congrArg some g))
    have l : b = (!f i) := by cases b <;> cases a : f i <;> simp_all
    rw [l]

theorem contact_iff (f : Ix n → Bool) (a : t ∈ options f) (b : u ∈ options f) :
    adjacent 4 (family n) (options f) t u ↔ t = u := by
  obtain ⟨i,rfl⟩ := mem_chosen.mp a
  obtain ⟨j,rfl⟩ := mem_chosen.mp b
  constructor
  · rintro ⟨p,q,g,h,k⟩
    have e := (singleton f _ a).unique g (opposite f i)
    have d := (singleton f _ b).unique h (opposite f j)
    subst p q
    have l : i = j := by simpa only [alt_contacts,reduceCtorEq,and_false,or_false] using
      (show Touch 4 (row i (some (!f i))) (row j (some (!f j))) from k)
    rw [l]
  intro e
  rw [←e]
  exact ⟨_,_,opposite f i,opposite f i,touch_self (row_size _ _)⟩

theorem score_options (f : Ix n → Bool) :
    privateContacts (family n) (options f) = n+7 := by
  have l : #(options f) = n+7 := chosen_count _
  apply Eq.trans _ l
  unfold privateContacts
  apply card_bij (fun z _ => z.1)
  · intro z g
    exact (mem_product.mp (mem_filter.mp g).1).1
  · rintro ⟨p,q⟩ g ⟨r,s⟩ h e
    obtain ⟨a,b⟩ := mem_filter.mp g
    obtain ⟨c,d⟩ := mem_filter.mp h
    have j := (contact_iff f (mem_product.mp a).1 (mem_product.mp a).2).mp b
    have k := (contact_iff f (mem_product.mp c).1 (mem_product.mp c).2).mp d
    exact Prod.ext e (j.symm.trans (e.trans k))
  intro t i
  exact ⟨(t,t),mem_filter.mpr ⟨mem_product.mpr ⟨i,i⟩,(contact_iff f i i).mpr rfl⟩,rfl⟩

end PrivateCover.Cycle
