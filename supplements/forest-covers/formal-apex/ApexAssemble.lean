module

public import ApexBook

/-! The local choices give a packing in the actual triple family. Every touching row is paid, including all rows outside the listed stars. -/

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

variable {σ : α → α} {P₀ : Row α} {δ : α → Entry α}

theorem Book.disjoint (b : Book F a y c X Z H σ J R P₀ δ)
    (u : x ∈ X) (v : z ∈ X) (d : x ≠ z) :
    Clear (cone x (δ x).marks) (cone z (δ z).marks) := by
  have p := (b.ok _ u).plan.batch
  have q := (b.ok _ v).plan.batch
  have h := b.stage.hub
  apply clear_cones (p.pay h.hard.size).pairs (q.pay h.hard.size).pairs d
    (away_mono (h.apart _ u _ v) p.subset) (away_mono (h.apart _ v _ u) q.subset)
  apply disjoint_left.mpr
  intro t i j
  exact b.stage.tag_unique u v d b.count ((b.ok _ u).ownership _ i) ((b.ok _ v).ownership _ j)

theorem Book.packing (b : Book F a y c X Z H σ J R P₀ δ) :
    Packed F (packedAt X δ ∪ cone y (regular X a c J R))
      ((∑ x ∈ X, #(δ x).marks) + #(regular X a c J R)) := by
  have o := b.stage.hub.hard.size
  have p : Packed F (packedAt X δ) (∑ x ∈ X, #(δ x).marks) :=
    Packed.many o (fun _ m => (b.ok _ m).plan.batch.pack)
      (fun _ m _ n d => b.disjoint m n d)
  apply p.join b.ledger.batch.pack o
  apply Clear.many
  intro x m
  have u := (b.ok _ m).plan
  exact u.free.clear (b.ledger.batch.pay o).pairs (u.batch.pay o).pairs
    (b.stage.hub.avoid x m).2.1 (b.ledger.disjoint_at m)

theorem Book.payments (b : Book F a y c X Z H σ J R P₀ δ) :
    Paid (pool F a y c X R δ ∪ paidAt X δ)
      (2 + #(charges F a y c X R δ) + ∑ x ∈ X, #(δ x).labels) :=
  b.ledger.paid.join (Paid.many (fun _ m => (b.ok _ m).plan.paid))

theorem Book.cover (b : Book F a y c X Z H σ J R P₀ δ) (m : t ∈ F)
    (n : Neighbour 2 (packedAt X δ ∪ cone y (regular X a c J R)) t) :
    Hits (pool F a y c X R δ ∪ paidAt X δ) t := by
  by_cases e : Disjoint X t
  swap
  · obtain ⟨x,i,j⟩ := not_disjoint_iff.mp e
    exact ((b.ok _ i).plan.hits m j).mono (b.paid i)
  by_cases f : y ∈ t
  · exact (b.ledger.hits m e f).mono subset_union_left
  have o := b.stage.hub.hard.size
  rcases touches_union.mp n with v | v
  · obtain ⟨x,i,j⟩ := touches_many v
    exact ((b.ok _ i).plan.outside o (fun h => disjoint_left.mp e i h) f j).mono (b.paid i)
  exact (covered_outside (b.ledger.batch.pay o).pairs f v).mono
    (b.ledger.tags.trans subset_union_left)

theorem Book.deficit (b : Book F a y c X Z H σ J R P₀ δ) :
    2*((∑ x ∈ X, #(δ x).marks) + #(regular X a c J R)) <
      2 + #(charges F a y c X R δ) + ∑ x ∈ X, #(δ x).labels := by
  by_contra v
  apply b.stage.hub.hard.block b.packing b.payments _ (le_of_not_gt v)
    (fun _ i j => b.cover i j)
  rw [←b.packing.size]
  apply card_pos.mpr
  obtain ⟨x,m⟩ := b.stage.hub.some
  obtain ⟨t,i⟩ := (b.ok _ m).positive
  exact ⟨_,mem_union_left _ (mem_biUnion.mpr ⟨_,m,mem_cone.mpr ⟨_,i,rfl⟩⟩)⟩

end Representatives.Positions.Forests.ApexProof
