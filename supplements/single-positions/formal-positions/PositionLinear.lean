module

public import PositionRotateDegree

/-! Lemma 5. Minimize the reciprocal degree sum with the union of representatives fixed. -/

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

variable {σ π : Row α → Row α}

def totalDegree (A : Family α) (mark : Row α → Row α) :=
  ∑ t ∈ A, #(neighbours (Mutual mark) A t)

theorem Spin.improve (p : Spin A B mark σ π) :
    totalDegree A (turn B mark σ) < totalDegree A mark := by
  obtain ⟨t,m⟩ := p.loop.some
  apply sum_lt_sum (fun _ i => p.weak i)
  exact ⟨t,p.part m,lt_of_le_of_lt (p.less m).1
    (lt_of_lt_of_le (by decide : 1 < 2) (p.less m).2)⟩

theorem Spin.all_marks (p : Spin A B mark σ π) :
    A.biUnion (turn B mark σ) = A.biUnion mark := by
  have a : (A \ B).biUnion (turn B mark σ) = (A \ B).biUnion mark := by
    apply biUnion_congr rfl
    intro t h
    exact ite_eq_right (mem_sdiff.mp h).2
  calc
    _ = (B ∪ (A \ B)).biUnion (turn B mark σ) := by
      rw [union_sdiff_of_subset p.part]
    _ = A.biUnion mark := by
      rw [union_biUnion,a,p.same_union,←union_biUnion,union_sdiff_of_subset p.part]

theorem path_marks (o : Uniform A) (m : Marks A mark) :
    ∃ f, Marks A f ∧ A.biUnion f = A.biUnion mark ∧ Paths (Mutual f) A := by
  let Q : ℕ → Prop := fun n =>
    ∃ f, Marks A f ∧ A.biUnion f = A.biUnion mark ∧ totalDegree A f = n
  have a : ∃ n, Q n := ⟨_,mark,m,rfl,rfl⟩
  obtain ⟨f,h,e,r⟩ := Nat.find_spec a
  have d := mutual_degree o h
  refine ⟨f,h,e,d,?_⟩
  intro Y s l
  by_contra ng
  obtain ⟨B,k,σ,π,v⟩ := obtain_orbit (d.restrict s) (fun _ _ q => q.symm)
    (fun _ q => q.1 rfl) l ng
  have p := show Spin A B f σ π from ⟨o,h,k.trans s,v⟩
  have c := Nat.find_min' a (show Q (totalDegree A (turn B f σ)) from
    ⟨_,p.new_marks,p.all_marks.trans e,rfl⟩)
  exact Nat.not_lt_of_ge c (p.improve.trans_eq r)

end Representatives.Positions
