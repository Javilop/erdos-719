module

public import PositionStep

/-! The five new points create exactly two additional rows and preserve pairwise avoidance. -/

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

namespace Sharp

theorem Step.forks (_h : Step R U x D y a b) :
    extend R U x D y a b = insert (fork D x a) (insert (fork D y b) (join R U y)) := rfl

theorem Step.renamed (h : Step R U x D y a b) : insert y U ∉ R :=
  fun i => h.fresh (h.old_sub (in_ground i (mem_insert_self _ _)))

theorem Step.ay (h : Step R U x D y a b) : a ≠ y :=
  fun e => disjoint_left.mp h.left_set (mem_insert_self _ _) (e.symm ▸ h.top_new)

theorem Step.fork_diff (h : Step R U x D y a b) : fork D x a ≠ fork D y b := by
  intro l
  have g : a ∈ fork D x a := mem_insert_of_mem (mem_insert_self _ _)
  rw [l,fork,mem_insert,mem_insert] at g
  exact g.elim h.ay (fun j => j.elim h.ne h.left)

theorem Step.new_right (h : Step R U x D y a b) : fork D y b ∉ join R U y :=
  fun i => disjoint_left.mp h.right_set (mem_insert_self _ _)
    (in_ground i (mem_insert_of_mem (mem_insert_self _ _)))

theorem Step.new_left (h : Step R U x D y a b) : fork D x a ∉ join R U y :=
  fun i => disjoint_left.mp h.left_set (mem_insert_self _ _)
    (in_ground i (mem_insert_of_mem (mem_insert_self _ _)))

theorem Step.introduced (h : Step R U x D y a b) : fork D x a ∉ mid R U D y b :=
  fun i => (mem_insert.mp i).elim h.fork_diff h.new_left

theorem Step.outer_size (h : Step R U x D y a b) : #(join R U y) = #(join R U x) := by
  rw [join,join,card_insert_of_notMem h.renamed,card_insert_of_notMem h.old.newRow]

theorem Step.size (h : Step R U x D y a b) :
    #(extend R U x D y a b) = #(join R U x) + 2 := by
  change #(insert (fork D x a) (mid R U D y b)) = _
  rw [card_insert_of_notMem h.introduced,mid,card_insert_of_notMem h.new_right,h.outer_size]

theorem uniform_put (o : Uniform A) (s : #t = 4) (q : ∀ u ∈ A, Avoid t u) :
    Uniform (insert t A) := by
  constructor
  · intro v i
    rcases mem_insert.mp i with rfl | m
    · exact s
    exact o.size _ m
  intro v i w j n
  rcases mem_insert.mp i with rfl | m
  · exact q _ ((mem_insert.mp j).resolve_left n.symm)
  rcases mem_insert.mp j with rfl | l
  · exact (q _ m).flip
  exact o.apart _ m _ l n

theorem Step.base_uniform (h : Step R U x D y a b) : Uniform (join R U y) := by
  have o := h.old.critical.rows
  refine uniform_put (o.shrink (subset_insert _ _))
    (by rw [card_insert_of_notMem (fun m => h.fresh (h.tail m)),h.old.triple]) ?_
  intro t i
  have q := o.apart _ (mem_insert_self _ _) _ (mem_insert_of_mem i)
    (fun e => h.old.newRow (e.symm ▸ i))
  refine le_trans (card_le_card ?_) q
  intro z l
  obtain ⟨m,n⟩ := mem_inter.mp l
  have p := (mem_insert.mp m).resolve_left (fun e => h.fresh (e ▸ h.old_sub (in_ground i n)))
  exact mem_inter.mpr ⟨mem_insert_of_mem p,n⟩

theorem fork_four (s : #D = 2) (c : a ∉ D)
    (d : Disjoint (insert a D) (ground A)) (i : x ∈ ground A) : #(fork D x a) = 4 := by
  rw [fork,card_insert_of_notMem (disjoint_left.mp d.symm i),card_insert_of_notMem c,s]

theorem fork_avoid (d : Disjoint (insert a D) (ground A)) (i : t ∈ A) :
    Avoid (fork D x a) t := by
  have s : fork D x a ∩ t ⊆ {x} := by
    intro z l
    obtain ⟨m,n⟩ := mem_inter.mp l
    exact mem_singleton.mpr ((mem_insert.mp m).resolve_right (fun k =>
      disjoint_left.mp d k (in_ground i n)))
  exact (card_le_card s).trans (by rw [card_singleton];decide)

theorem Step.uniform (h : Step R U x D y a b) : Uniform (extend R U x D y a b) := by
  have g := uniform_put h.base_uniform (fork_four h.pair h.right h.right_set h.top_new)
    (fun _ m => fork_avoid h.right_set m)
  refine uniform_put g (fork_four h.pair h.left h.left_set h.root_new) ?_
  intro t m
  rcases mem_insert.mp m with rfl | i
  swap
  · exact fork_avoid h.left_set i
  apply le_trans _ h.pair.le
  apply card_le_card
  intro z i
  have ax := h.xy
  have ay := h.ay
  have xb : x ≠ b := fun e => disjoint_left.mp h.right_set.symm h.root_new (by rw [e];simp)
  have ab := h.ne
  simp only [mem_inter,fork,mem_insert] at i
  grind only

end Sharp

end Representatives.Positions
