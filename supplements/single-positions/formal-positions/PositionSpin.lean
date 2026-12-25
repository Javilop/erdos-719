module

public import PositionMutual
public import PositionOrbit

/-! Rotate the representatives around a reciprocal cycle. Every point on the cycle comes from the same vertex or one of its two neighbors. -/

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

structure Spin (A B : Family α) (mark σ π : Row α → Row α) : Prop where
  rows : Uniform A
  marks : Marks A mark
  part : B ⊆ A
  loop : Orbit (Mutual mark) B σ π

def turn (B : Family α) (mark σ : Row α → Row α) (t : Row α) :=
  if t ∈ B then t \ σ t else mark t

theorem Spin.after (p : Spin A B mark σ π) (m : t ∈ B) :
    Mutual mark t (σ t) := p.loop.edges.edge _ m

theorem Spin.before (p : Spin A B mark σ π) (m : t ∈ B) :
    Mutual mark t (π t) := by
  have d := p.after (p.loop.pred _ m)
  rw [p.loop.right _ m] at d
  exact d.symm

theorem Spin.different (p : Spin A B mark σ π) (m : t ∈ B) :
    σ t ≠ π t := by
  intro e
  exact p.loop.edges.forward _ m (p.loop.succ _ m)
    ((congrArg σ e).trans (p.loop.right _ m))

theorem Spin.split (p : Spin A B mark σ π) (m : t ∈ B) (a : x ∈ t) :
    x ∈ mark t ∨ x ∈ mark (π t) ∨ x ∈ mark (σ t) := by
  have h := p.part m
  have l := p.part (p.loop.succ _ m)
  have k := p.part (p.loop.pred _ m)
  obtain ⟨y,b,c⟩ := (p.after m).difference p.marks h l
  obtain ⟨z,d,e⟩ := (p.before m).difference p.marks h k
  have n : y ≠ z := fun q => p.different m (mark_unique p.marks l k c (q.symm ▸ e))
  have g : #(t \ mark t) = 2 := by
    rw [card_sdiff_of_subset (p.marks.subset _ h),p.rows.size _ h,p.marks.size _ h]
  by_cases r : x ∈ mark t
  · exact .inl r
  rcases third g.le b d n (mem_sdiff.mpr ⟨a,r⟩) with rfl | rfl
  · exact .inr (.inr c)
  exact .inr (.inl e)

theorem Spin.turn_point (p : Spin A B mark σ π) (m : t ∈ B)
    (a : x ∈ turn B mark σ t) :
    x ∈ t ∧ x ∉ σ t ∧ (x ∈ mark t ∨ x ∈ mark (π t)) := by
  rw [turn,ite_eq_left m] at a
  obtain ⟨b,c⟩ := mem_sdiff.mp a
  refine ⟨b,c,?_⟩
  rcases p.split m b with r | r | r
  · exact .inl r
  · exact .inr r
  exact False.elim (c (p.marks.subset _ (p.part (p.loop.succ _ m)) r))

theorem Spin.outside (p : Spin A B mark σ π) (m : t ∈ B)
    (l : u ∈ A) (n : u ∉ B) : Disjoint (mark u) t := by
  refine disjoint_left.mpr ?_
  intro x a b
  have k : ∀ w ∈ B, x ∉ mark w := fun _ h q =>
    n ((mark_unique p.marks l (p.part h) a q).symm ▸ h)
  rcases p.split m b with r | r | r
  · exact k _ m r
  · exact k _ (p.loop.pred _ m) r
  exact k _ (p.loop.succ _ m) r

end Representatives.Positions
