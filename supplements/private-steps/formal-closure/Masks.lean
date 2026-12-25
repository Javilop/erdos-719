module

public import RichCover
public import Mathlib.Data.Nat.BitIndices
import all PrivateDirections
import all Init.Data.Nat.Power2.Basic

/-! Bit masks for a finite set of named points. Tests are simple operations on naturals, and are evaluated by the kernel. -/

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

def bits (m : ℕ) := m.bitIndices.toFinset

def left (m n : ℕ) := m ^^^ (m &&& n)

def tail (m : ℕ) := m &&& (m - 1)

def near (m n : ℕ) := tail (left m n) == 0

def splitPair (m : ℕ) := [tail m, m ^^^ tail m]

def around (m n : ℕ) :=
  (splitPair (left m n)).flatMap fun a =>
    (splitPair (left n m)).map fun b => m ^^^ a ^^^ b

theorem mem_bits : i ∈ bits m ↔ m.testBit i = true := by
  simp only [bits,List.mem_toFinset,Nat.mem_bitIndices]

theorem bits_inj (e : bits m = bits n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  have g : i ∈ bits m ↔ i ∈ bits n := by rw [e]
  rw [mem_bits,mem_bits] at g
  exact Bool.eq_iff_iff.mpr g

theorem bits_empty : bits 0 = ∅ := by simp [bits]
theorem bits_single : bits (2 ^ i) = {i} := by simp [bits]

theorem bits_left : bits (left m n) = bits m \ bits n := by
  ext i
  simp only [left,mem_bits,mem_sdiff,Nat.testBit_and,Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> decide

theorem bits_or : bits (m ||| n) = bits m ∪ bits n := by
  ext i
  simp only [mem_bits,mem_union,Nat.testBit_or,Bool.or_eq_true]

theorem bits_xor : bits (m ^^^ n) = (bits m \ bits n) ∪ (bits n \ bits m) := by
  ext i
  simp only [mem_bits,mem_union,mem_sdiff,Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> decide

theorem tail_sub (m : ℕ) : bits (tail m) ⊆ bits m := by
  intro i hi
  rw [mem_bits,tail,Nat.testBit_and,Bool.and_eq_true] at hi
  exact mem_bits.mpr hi.1

theorem small : tail m = 0 ↔ #(bits m) ≤ 1 := by
  by_cases e : m = 0
  · subst m
    simp [bits_empty,tail]
  rw [tail,Nat.and_sub_one_eq_zero_iff_isPowerOfTwo e]
  constructor
  · rintro ⟨i,rfl⟩
    rw [bits_single,card_singleton]
  · intro l
    have d : 0 < #(bits m) := Nat.pos_of_ne_zero fun g =>
      e (bits_inj ((card_eq_zero.mp g).trans bits_empty.symm))
    obtain ⟨i,hi⟩ := card_eq_one.mp (by omega : #(bits m) = 1)
    exact ⟨i,bits_inj (hi.trans bits_single.symm)⟩

theorem pair_bits (s : #(bits m) = 2) (a : i ∈ bits m) : 2 ^ i ∈ splitPair m := by
  have nz : tail m ≠ 0 := fun e => by have := small.mp e;omega
  have sub := tail_sub m
  have proper : tail m < m := by
    have g : m ≠ 0 := by intro e;rw [e,bits_empty,card_empty] at s;omega
    exact lt_of_le_of_lt Nat.and_le_right (by omega : m - 1 < m)
  have st : #(bits (tail m)) < #(bits m) :=
    card_lt_card ⟨sub,fun l => proper.ne (bits_inj (Subset.antisymm sub l))⟩
  have d : 0 < #(bits (tail m)) := Nat.pos_of_ne_zero fun g =>
    nz (bits_inj ((card_eq_zero.mp g).trans bits_empty.symm))
  simp only [splitPair,List.mem_cons,List.not_mem_nil,or_false]
  by_cases b : i ∈ bits (tail m)
  · exact .inl (bits_inj (by
      rw [bits_single]
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr b) (by simp;omega)))
  right
  apply bits_inj
  rw [bits_single,bits_xor,sdiff_eq_empty_iff_subset.mpr sub,union_empty]
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨a,b⟩)) (by
    have := card_sdiff_add_card_eq_card sub
    rw [card_singleton];omega)

end PrivateCover.Full.Finite
