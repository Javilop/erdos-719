module

public import ApexOrder

/-! On five vertices every point misses at most one other point. -/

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


theorem apart_three (p : ¬Adj G x y) (q : ¬Adj G x z) (r : ¬Adj G y z) :
    Independent G {x,y,z} := by
  intro _ a _ b e
  simp only [mem_insert,mem_singleton] at a b
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;>
    first | exact e.1 rfl | exact p e | exact q e | exact r e |
      exact p e.flip | exact q e.flip | exact r e.flip

theorem on_three (p : ¬Adj G x y) (q : ¬Adj G x z) (o : Sets 2 G) (m : t ∈ G)
    (s : t ⊆ {x,y,z}) : t = {y,z} := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp (o _ m)
  have f : Adj G a b := ⟨n,m⟩
  have i := s (mem_insert_self _ _)
  have j := s (mem_insert_of_mem (mem_singleton_self _))
  simp only [mem_insert,mem_singleton] at i j
  rcases i with rfl | rfl | rfl <;> rcases j with rfl | rfl | rfl <;>
    first | exact False.elim (n rfl) | exact False.elim (p f) | exact False.elim (q f) |
      exact False.elim (p f.flip) | exact False.elim (q f.flip) | rfl | exact pair_comm _ _

theorem Rigid.five (h : Rigid G) (o : #(ground G) = 5)
    (a : x ∈ ground G) (b : y ∈ ground G) (c : z ∈ ground G)
    (n : x ≠ y) (l : x ≠ z) (d : y ≠ z) (p : ¬Adj G x y) : Adj G x z := by
  by_contra q
  have g : ({x,y,z} : Row α) ⊆ ground G :=
    insert_subset a (insert_subset b (singleton_subset_iff.mpr c))
  have card := card_triple_eq_three_iff.mpr ⟨n,l,d⟩
  have r : Adj G y z := by
    by_contra k
    have e := h.independent (apart_three p q k) g (insert_nonempty _ _)
    rw [card,o] at e
    omega
  obtain ⟨_,u,v⟩ := mem_ground.mp a
  obtain ⟨w,e,_⟩ := in_edge h.size u v
  let t : Row α := {x,w}
  let s : Row α := {y,z}
  have j : Disjoint t s := by
    apply disjoint_left.mpr
    intro m i k
    have i' : m = x ∨ m = w := by simpa [t] using i
    have k' : m = y ∨ m = z := by simpa [s] using k
    rcases i' with rfl | rfl <;> rcases k' with rfl | rfl <;>
      first | exact n rfl | exact l rfl | exact p e | exact q e
  have ne : t ≠ s := fun f => disjoint_left.mp j (mem_insert_self _ _) (f ▸ mem_insert_self _ _)
  have f : ground ({s} : Family α) = s := by simp [ground]
  have k := card_sdiff_add_card_eq_card g
  apply h.stuck
  refine ⟨{t,s},insert_subset e.2 (singleton_subset_iff.mpr r.2),insert_nonempty _ _,
    (single_matching _).add (by rw [f];exact j),ground G \ {x,y,z},?_,?_⟩
  · rw [card_pair_eq_two_iff.mpr ne]
    omega
  intro u i m _
  by_contra w
  have v : u ⊆ {x,y,z} := fun a k => by_contra fun b =>
    w ⟨a,mem_sdiff.mpr ⟨in_ground i k,b⟩,k⟩
  exact m (mem_insert_of_mem (mem_singleton.mpr (on_three p q h.size i v)))

end Representatives.Positions.Forests.ApexProof
