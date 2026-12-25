module

public import ApexDesk

/-! Translating the local prescriptions into packed rows, with full coverage of their stars. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions.Forests.ApexProof
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F G D A B T J R Q M P E L U : Family α}
  {W X Y Z C H I K V S t u p q r s : Row α}
  {a b c d e f g h i j k l x y z v w a' b' c' x' y' : α} {m n : ℕ}


structure LeafPlan (F : Family α) (x y : α) (Q B M L : Family α) (m k : ℕ) : Prop where
  batch : Batch (star F x) M m
  paid : Paid L k
  free : Free Q y M
  close : ∀ t ∈ star F x, Hits (B ∪ L) (insert x t)
  tags : ∀ t ∈ M, y ∉ t → t ∈ B ∪ L

variable {H₀ : Family α} {k₀ : ℕ}

theorem Spot.realize (p : Spot (star F x) y M H₀ E C m k₀)
    (u : H₀ ⊆ B) (v : Free Q y M) :
    LeafPlan F x y Q B M (E ∪ spokes x (C.erase x)) m k₀ := by
  have g : Paid E #E := ⟨p.labels,le_rfl⟩
  have l := g.join (Paid.spokes_at x C)
  refine ⟨p.batch,⟨l.pairs,l.cost.trans p.cost⟩,v,?_,?_⟩
  · intro t i
    rcases p.close _ i with s | s | s
    · exact hit_paid (mem_union_left _ (u s)) x
    · exact hit_paid (mem_union_right _ (mem_union_left _ s)) x
    exact (hit_spoke s (mem_point_link.mp i).1).mono (subset_union_right.trans subset_union_right)
  intro t i n
  exact mem_union.mpr ((p.tags _ i n).imp (@u _) (fun s => mem_union_left _ s))

theorem Desk.batch (p : Desk G y X Q B n) : Batch G Q #Q := ⟨p.subset,p.disjoint,rfl⟩

theorem Desk.disjoint_at (p : Desk G y X Q B n) (m : x ∈ X) :
    x ∉ ground Q := fun i => disjoint_left.mp p.avoids m i

theorem Desk.hits (p : Desk (star F y) y X Q B n) (v : t ∈ F) (e : Disjoint X t)
    (z : y ∈ t) : Hits B t := by
  have l := p.close _ (erase_link v z) (e.mono_right (erase_subset _ _))
  rwa [insert_erase z] at l

theorem LeafPlan.hits (p : LeafPlan F x y Q B M L m k₀) (i : t ∈ F) (j : x ∈ t) :
    Hits (B ∪ L) t := by
  have h := p.close _ (erase_link i j)
  rwa [insert_erase j] at h

theorem LeafPlan.outside (p : LeafPlan F x y Q B M L m k₀) (o : Sets 3 F)
    (i : x ∉ t) (j : y ∉ t) (k : Neighbour 2 (cone x M) t) : Hits (B ∪ L) t := by
  obtain ⟨q,a,b⟩ := covered_outside (p.batch.pay o).pairs i k
  exact ⟨q,p.tags _ a (fun h => j (b h)),b⟩

theorem Hard.single (o : Hard F) (d : x ≠ y) (p : Desk (star F y) y {x} Q B n)
    (r : LeafPlan F x y Q B M L m k₀) (l : 0 < m) (b : n+k₀ ≤ 2*(m+#Q)) : False := by
  have sep := r.free.clear (p.batch.pay o.size).pairs (r.batch.pay o.size).pairs d
    (p.disjoint_at (mem_singleton_self _))
  apply o.block (r.batch.pack.join p.batch.pack o.size sep) (p.paid.join r.paid) (by omega) b
  intro t i w
  by_cases a : x ∈ t
  · exact r.hits i a
  by_cases e : y ∈ t
  · exact (p.hits i (disjoint_singleton_left.mpr a) e).mono subset_union_left
  rcases touches_union.mp w with k | k
  · exact r.outside o.size a e k
  exact (covered_outside (p.batch.pay o.size).pairs e k).mono (p.tags.trans subset_union_left)

theorem Hard.spot (o : Hard F) (d : x ≠ y) (p : Desk (star F y) y {x} Q B n)
    (r : Spot (star F x) y M H₀ E C m k₀) (u : H₀ ⊆ B)
    (v : Free Q y M) (l : 0 < m) (b : n+k₀ ≤ 2*(m+#Q)) : False :=
  o.single d p (r.realize u v) l b

end Representatives.Positions.Forests.ApexProof
