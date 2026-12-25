module

public import PositionSharpBad

/-! The renamed row introduces one new point. The two inserted rows use four further fresh points, so the global shortfall stays exactly one point. -/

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

theorem ground_mono (s : A ⊆ B) : ground A ⊆ ground B := by
  intro z i
  obtain ⟨t,a,b⟩ := mem_ground.mp i
  exact mem_ground.mpr ⟨_,s a,b⟩

theorem join_ground (R : Family α) (U : Row α) (x : α) :
    ground (join R U x) = insert x (U ∪ ground R) := by
  rw [join,ground_insert,insert_union]

theorem Step.full_base (h : Step R U x D y a b) :
    ground (join R U y) = insert y (ground (join R U x)) := by
  rw [join_ground,join_ground,insert_eq_of_mem (mem_union_right U h.old.used)]

theorem Step.five (h : Step R U x D y a b) :
    #(insert a (insert b (insert y D))) = 5 := by
  have yun : y ∉ insert a (insert b D) :=
    disjoint_left.mp h.free.symm (mem_insert_self _ _)
  rw [insert_comm b y,insert_comm a y,card_insert_of_notMem yun,
    card_insert_of_notMem (show a ∉ insert b D by
      exact fun q => (mem_insert.mp q).elim h.ne h.left),
    card_insert_of_notMem h.right,h.pair]

theorem Step.five_free (h : Step R U x D y a b) :
    Disjoint (insert a (insert b (insert y D))) (ground (join R U x)) := by
  rw [insert_comm b y,insert_comm a y]
  apply disjoint_left.mpr
  intro z i j
  rcases mem_insert.mp i with rfl | l
  · exact h.fresh j
  exact disjoint_left.mp h.free l (mem_insert_of_mem j)

theorem Step.full_ground (h : Step R U x D y a b) :
    ground (extend R U x D y a b) = insert a (insert b (insert y D)) ∪ ground (join R U x) := by
  rw [h.forks,ground_insert,ground_insert,h.full_base]
  have l := h.root
  ext z
  simp only [mem_union,fork,mem_insert]
  grind only

theorem Step.deficit (h : Step R U x D y a b) :
    5 * #(extend R U x D y a b) = 2 * #(ground (extend R U x D y a b)) + 2 := by
  rw [h.size,h.full_ground,card_union_of_disjoint h.five_free,h.five]
  have := h.old.critical.deficit
  omega

theorem Step.renamed_shrink (h : Step R U x D y a b) (s : B ⊆ R) :
    #(ground (join B U x)) ≤ #(ground (join B U y)) := by
  have v : U ∪ ground B ⊆ ground (join R U x) :=
    union_subset h.tail ((ground_mono s).trans h.old_sub)
  rw [join_ground,join_ground,card_insert_of_notMem (fun i => h.fresh (v i))]
  exact card_insert_le _ _

theorem Step.shift_mem (h : Step R U x D y a b) (q : B ⊆ join R U y)
    (m : insert y U ∈ B) :
    ∃ G ⊆ R, B = join G U y ∧ #(join G U x) = #B ∧
      (join G U x = join R U x → B = join R U y) := by
  let G := B.erase (insert y U)
  have s : G ⊆ R := fun _ i =>
    (mem_insert.mp (q (mem_erase.mp i).2)).resolve_left (mem_erase.mp i).1
  have e : B = join G U y := (insert_erase m).symm
  have w : insert x U ∉ G := fun i => h.old.newRow (s i)
  refine ⟨G,s,e,?_,?_⟩
  · rw [e,join,join,card_insert_of_notMem w,card_insert_of_notMem (fun i => h.renamed (s i))]
  intro f
  have t := congrArg (fun S : Family α => S.erase (insert x U)) f
  simp only [join,erase_insert w,erase_insert h.old.newRow] at t
  rw [e,t]

end Sharp

end Representatives.Positions
