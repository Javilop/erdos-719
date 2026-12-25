module

public import Masks
import all PrivateDirections

/-! Coordinates on a finite support, with an arbitrary untouched core. All comparisons are preserved in both directions. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Finite
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g : α} {i j l m n o : ℕ}

structure Chart (α : Type*) where
  core : Row α
  named : Row α
  label : α → ℕ
  inj : Set.InjOn label named
  sep : ∀ a ∈ named, a ∉ core

variable {X : Chart α}

def Chart.mark (X : Chart α) (a : α) := 2 ^ X.label a
def Chart.val (X : Chart α) (m : ℕ) :=
  X.core ∪ X.named.filter (fun a => X.label a ∈ bits m)

def Legal (X : Chart α) (m : ℕ) := bits m ⊆ X.named.image X.label

def Says (X : Chart α) (u : Row α) (m : ℕ) := Legal X m ∧ X.val m = u

def Point (X : Chart α) (a : α) (n : ℕ) := a ∈ X.named ∧ n = X.mark a

theorem mem_val : a ∈ X.val m ↔ a ∈ X.core ∨ (a ∈ X.named ∧ X.label a ∈ bits m) := by
  simp only [Chart.val,mem_union,mem_filter]

theorem val_named (e : a ∈ X.named) : a ∈ X.val m ↔ X.label a ∈ bits m :=
  mem_val.trans ((or_iff_right (X.sep _ e)).trans (and_iff_right e))

omit [DecidableEq α] in
theorem Legal.pick (x : Legal X m) (g : i ∈ bits m) : ∃ a ∈ X.named, X.label a = i :=
  mem_image.mp (x g)

omit [DecidableEq α] in
theorem Legal.xor (x : Legal X m) (y : Legal X n) : Legal X (m ^^^ n) := by
  unfold Legal
  rw [bits_xor]
  exact union_subset (sdiff_subset.trans x) (sdiff_subset.trans y)

omit [DecidableEq α] in
theorem Point.legal (a' : Point X a i) : Legal X i := by
  unfold Legal
  rw [a'.2,Chart.mark,bits_single]
  exact singleton_subset_iff.mpr (mem_image_of_mem _ a'.1)

omit [DecidableEq α] in
theorem Point.bit (a' : Point X a i) (b' : b ∈ X.named) : X.label b ∈ bits i ↔ b = a := by
  rw [a'.2,Chart.mark,bits_single,mem_singleton]
  exact ⟨fun g => X.inj b' a'.1 g,fun e => e ▸ rfl⟩

omit [DecidableEq α] in
theorem Point.inj (a' : Point X a i) (b' : Point X b j) : i = j ↔ a = b := by
  rw [a'.2,b'.2,Chart.mark,Chart.mark]
  exact ⟨fun g => X.inj a'.1 b'.1 (Nat.pow_right_injective (by decide : 2 > 1) g),
    fun e => e ▸ rfl⟩

theorem val_diff (m n : ℕ) (X : Chart α) : X.val m \ X.val n ⊆ X.named := by
  intro a ha
  obtain ⟨x,y⟩ := mem_sdiff.mp ha
  exact ((mem_val.mp x).resolve_left (fun g => y (mem_val.mpr (.inl g)))).1

theorem Legal.images (l : Legal X m) (n : ℕ) :
    (X.val m \ X.val n).image X.label = bits (left m n) := by
  rw [bits_left]
  ext i
  constructor
  · intro j
    obtain ⟨a,h,rfl⟩ := mem_image.mp j
    have e := val_diff _ _ _ h
    obtain ⟨x,y⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(val_named e).mp x,mt (val_named e).mpr y⟩
  intro h
  obtain ⟨x,y⟩ := mem_sdiff.mp h
  obtain ⟨a,e,rfl⟩ := l.pick x
  exact mem_image.mpr ⟨a,mem_sdiff.mpr ⟨(val_named e).mpr x,mt (val_named e).mp y⟩,rfl⟩

theorem Legal.size (l : Legal X m) (n : ℕ) :
    #(bits (left m n)) = #(X.val m \ X.val n) := by
  rw [← l.images]
  exact card_image_of_injOn fun _ a _ b => X.inj (val_diff _ _ _ a) (val_diff _ _ _ b)

theorem Legal.test (l : Legal X m) (s : #(X.val m) = k) (n : ℕ) :
    near m n = true ↔ Touch k (X.val m) (X.val n) := by
  rw [near,beq_iff_eq,small,l.size]
  exact ⟨touch_of_small s,diffSmall s⟩

theorem Legal.avoid (l : Legal X m) (s : #(X.val m) = k) (n : ℕ) :
    near m n = false ↔ Avoid k (X.val m) (X.val n) := by
  rw [← not_touch,← l.test s]
  simp

theorem Legal.inj (a : Legal X m) (b : Legal X n) : X.val m = X.val n ↔ m = n := by
  refine ⟨fun e => bits_inj (Subset.antisymm ?_ ?_),fun e => e ▸ rfl⟩
  · intro i hi
    obtain ⟨x,l,rfl⟩ := a.pick hi
    exact (val_named l).mp (e ▸ (val_named l).mpr hi)
  intro i hi
  obtain ⟨x,l,rfl⟩ := b.pick hi
  exact (val_named l).mp (e.symm ▸ (val_named l).mpr hi)

theorem Says.equal (x : Says X u m) (y : Says X v n) : u = v ↔ m = n := by
  rw [← x.2,← y.2,x.1.inj y.1]

theorem Says.near (x : Says X u m) (y : Says X v n) (s : #u = k) :
    Full.Finite.near m n = true ↔ Touch k u v := by
  rw [← x.2] at s
  rw [x.1.test s,x.2,y.2]

theorem Says.avoid (x : Says X u m) (y : Says X v n) (s : #u = k) :
    Full.Finite.near m n = false ↔ Avoid k u v := by
  rw [← x.2] at s
  rw [x.1.avoid s,x.2,y.2]

end PrivateCover.Full.Finite
