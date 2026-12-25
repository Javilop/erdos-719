module

public import Chart
import all PrivateDirections

/-! Encoding a replacement. Every common neighbour of distinct packing members is among four computed masks. -/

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

variable {X : Chart α}

theorem Says.step (x : Says X u m) (g : Move u v d e) (j : Point X d i) (l : Point X e n) :
    Says X v (m ^^^ i ^^^ n) := by
  refine ⟨(x.1.xor j.legal).xor l.legal,?_⟩
  ext a
  rw [g.mem]
  by_cases b : a ∈ X.named
  · have h : X.label a ∈ bits m ↔ a ∈ u := by rw [← val_named b,x.2]
    have z := g.lost.1
    have r := g.fresh.2
    rw [val_named b,bits_xor,bits_xor]
    simp only [mem_sdiff,mem_union,j.bit b,l.bit b,h]
    grind only
  have neq : a ≠ d := fun t => b (t.symm ▸ j.1)
  have neq' : a ≠ e := fun t => b (t.symm ▸ l.1)
  rw [← x.2,mem_val,mem_val]
  simp [b,neq,neq']

theorem Says.axis (x : Says X u m) (y : Says X v n) (a' : a ∈ u) (b' : a ∉ v)
    (s : #(u \ v) = 2) :
    Point X a (X.mark a) ∧ X.mark a ∈ splitPair (left m n) := by
  rw [← x.2] at a' s
  rw [← y.2] at b' s
  have g := mem_sdiff.mpr ⟨a',b'⟩
  refine ⟨⟨val_diff _ _ _ g,rfl⟩,pair_bits ((x.1.size n).trans s) ?_⟩
  rw [← x.1.images]
  exact mem_image_of_mem _ g

theorem Says.around (x : Says X u m) (y : Says X v n) (su : #u = k) (sv : #v = k)
    (sz : #z = k) (uv : Avoid k u v) (uz : Touch k u z) (vz : Touch k v z) :
    ∃ l ∈ Full.Finite.around m n, Says X z l := by
  have e : u ≠ z := fun a => disjoint_tests (rev vz) (a ▸ uv)
  have cv := (common sz uz vz uv).1
  have g := card_sdiff_add_card_inter u v
  have f := card_sdiff_add_card_inter v u
  rw [inter_comm v u] at f
  have a : #(u \ v) = 2 := by omega
  have b : #(v \ u) = 2 := by omega
  obtain ⟨d,_⟩ := card_pos.mp (by omega : 0 < #u)
  have : Nonempty α := ⟨d⟩
  have w := move_touch su sz e uz
  have j := w.common su sz uv vz
  obtain ⟨i,hi⟩ := x.axis y w.lost.1 j.1 a
  obtain ⟨l,hl⟩ := y.axis x j.2 w.fresh.2 b
  exact ⟨_,List.mem_flatMap.mpr ⟨_,hi,List.mem_map.mpr ⟨_,hl,rfl⟩⟩,x.step w i l⟩

theorem Says.point_mem (x : Says X u m) (p : Point X a i) :
    (i &&& m == i) = true ↔ a ∈ u := by
  rw [beq_iff_eq,← x.2,val_named p.1,p.2,Chart.mark]
  constructor
  · intro j
    have l := congrArg (fun n : ℕ => n.testBit (X.label a)) j
    simpa [mem_bits,Nat.testBit_and] using l
  intro l
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases e : X.label a = j
  · subst j
    simp [mem_bits.mp l]
  simp [e]

end PrivateCover.Full.Finite
