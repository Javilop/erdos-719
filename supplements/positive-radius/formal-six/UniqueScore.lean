module

public import UniqueWalk
import all PrivateDirections

/-! Maximality of the initial contact score rules out all cross-component private contacts once representatives and private rows are compatible. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

variable {B' : Finset (Piece α)} {s₁ s₂ s₃ : Roster α} {e₁ e₂ e₃ : Entry α}

variable {Y : Scene 4 F M} {S : Piece α → Roster α}


theorem Division.score [Nonempty α] (d : Division Y M B') (o : Opt F M) :
    Unique.score (initial Y M) ≤ ∑ C ∈ B', Unique.score (initial Y C) := by
  have sub : meet (initial Y M) ⊆ B'.biUnion (fun C => meet (initial Y C)) := by
    rintro ⟨e,f⟩ h
    obtain ⟨a,b,t⟩ := mem_meet.mp h
    obtain ⟨u,i,rfl⟩ := mem_image.mp a
    obtain ⟨v,j,rfl⟩ := mem_image.mp b
    obtain ⟨C,c,r⟩ := d.cover _ i
    have l : v ∈ C := by
      by_cases n : u = v
      · exact n ▸ r
      exact d.closed _ c _ r _ (o.adjacent Y i j n t)
    exact mem_biUnion.mpr ⟨C,c,mem_meet.mpr ⟨initial_mem r,initial_mem l,t⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

theorem Consistent.disjoint (k : Consistent B' S) (h : Admissible Y B' S)
    (a : I ∈ B') (b : J ∈ B') (n : I ≠ J) : Disjoint (S I) (S J) :=
  disjoint_left.mpr fun _ e f => avoids_ne (Y.frame.size _ ((h _ a).valid.good _ e).1)
    (k _ a _ b n _ (Uses.first e) _ f) rfl

theorem Consistent.count [Nonempty α] (d : Division Y M B') (k : Consistent B' S) (h : Admissible Y B' S) :
    #(B'.biUnion S) = #M := by
  rw [card_biUnion (fun _ a _ b => k.disjoint h a b)]
  exact (sum_congr rfl fun _ i => (h _ i).count).trans d.count

theorem Consistent.peak [Nonempty α] (d : Division Y M B') (o : Best Y)
    (k : Consistent B' S) (h : Admissible Y B' S) (a : #(M \ rows (B'.biUnion S)) ≤ 6) :
    B'.biUnion (fun C => meet (S C)) = meet (B'.biUnion S) := by
  apply eq_of_subset_of_card_le
  · rintro ⟨e,f⟩ g
    obtain ⟨C,c,r⟩ := mem_biUnion.mp g
    obtain ⟨a,b,t⟩ := mem_meet.mp r
    exact mem_meet.mpr ⟨mem_biUnion.mpr ⟨C,c,a⟩,mem_biUnion.mpr ⟨C,c,b⟩,t⟩
  have g : (B' : Set (Piece α)).PairwiseDisjoint (fun C => meet (S C)) := by
    intro I i J j n
    apply disjoint_left.mpr
    rintro ⟨e,f⟩ a b
    exact disjoint_left.mp (k.disjoint h i j n) (mem_meet.mp a).1 (mem_meet.mp b).1
  rw [card_biUnion g]
  exact (o.score_le _ (k.valid fun _ i => (h _ i).valid) (k.count d h) a).trans
    ((d.score o.opt).trans (sum_le_sum fun _ i => (h _ i).lower))

theorem Consistent.full [Nonempty α] (d : Division Y M B') (o : Best Y)
    (k : Consistent B' S) (h : Admissible Y B' S) (a' : #(M \ rows (B'.biUnion S)) ≤ 6) :
    Compatible B' S := by
  rintro I i J j n x ⟨e,a,rfl | rfl⟩ y ⟨f,b,rfl | rfl⟩
  · exact k _ i _ j n _ (Uses.first a) _ b
  · exact flip (k _ j _ i n.symm _ (Uses.second b) _ a)
  · exact k _ i _ j n _ (Uses.second a) _ b
  apply not_touch.mp
  intro t
  have m : (e,f) ∈ meet (B'.biUnion S) :=
    mem_meet.mpr ⟨mem_biUnion.mpr ⟨_,i,a⟩,mem_biUnion.mpr ⟨_,j,b⟩,t⟩
  rw [←k.peak d o h a'] at m
  obtain ⟨K,l,r⟩ := mem_biUnion.mp m
  have s : I = K := by_contra fun ng =>
    disjoint_left.mp (k.disjoint h i l ng) a (mem_meet.mp r).1
  have z : J = K := by_contra fun ng =>
    disjoint_left.mp (k.disjoint h j l ng) b (mem_meet.mp r).2.1
  exact n (s.trans z.symm)

end PrivateCover.Full.Unique
