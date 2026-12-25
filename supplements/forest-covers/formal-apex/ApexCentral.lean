module

public import ApexOffers

/-! A matching on rows through y that avoid the leaves. Any already-paid ordinary pairs can be replaced by other covers. -/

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


structure Central (G : Family α) (a c : α) (X : Row α) (J R : Family α) : Prop where
  inside : J ⊆ mainGraph G a c X
  extra : R ⊆ G
  outer : Disjoint (mainGraph G a c X) R
  avoids : Disjoint X (ground (J ∪ R))
  matching : Matching (J ∪ R)

def boundary (a y c : α) : Family α := {{a,y},{y,c}}

theorem Central.both (h : Central G a c X J R) : J ∪ R ⊆ G :=
  union_subset (h.inside.trans (induced_sub _ _)) h.extra

theorem Central.count (h : Central G a c X J R) : #(J ∪ R) = #J + #R :=
  card_union_of_disjoint (h.outer.mono_left h.inside)

theorem Central.in_ordinary (h : Central G a c X J R)
    (w : t ∈ mainGraph G a c X) (e : t ∈ J ∪ R) : t ∈ J :=
  (mem_union.mp e).resolve_right (fun k => disjoint_left.mp h.outer w k)

theorem Hub.link (h : Hub F a y c X) : Rigid (star F y) := h.hard.point h.active

theorem Hub.ordinary_forest (h : Hub F a y c X) : Forest (mainGraph (star F y) a c X) :=
  h.forest.shrink subset_union_left

theorem Hub.pays (h : Hub F a y c X) (z : Central (star F y) a c X J R)
    (p : Paid L n) (q : J ⊆ L)
    (b : ∀ t ∈ mainGraph (star F y) a c X, Hits L (insert y t))
    (v : Paid E m) (first : a ∈ ground (star F y) → ({a,y} : Row α) ∈ E)
    (second : ({y,c} : Row α) ∈ E) :
    Desk (star F y) y X (J ∪ R) (E ∪ R ∪ L) (m+#R+n) := by
  have u : Paid R #R := ⟨edge_sets h.link.size z.extra,le_rfl⟩
  refine ⟨z.both,z.matching,z.avoids,(v.join u).join p,
    union_subset (q.trans subset_union_right) (subset_union_right.trans subset_union_left),?_⟩
  intro t i d
  by_cases k : a ∈ t
  · have l := first (in_ground i k)
    rw [pair_comm] at l
    exact ⟨_,mem_union_left _ (mem_union_left _ l),insert_subset_insert y (singleton_subset_iff.mpr k)⟩
  by_cases s : c ∈ t
  · exact ⟨_,mem_union_left _ (mem_union_left _ second),
      insert_subset_insert y (singleton_subset_iff.mpr s)⟩
  exact (b _ (mem_main.mpr ⟨i,k,s,d⟩)).mono subset_union_right

theorem Hub.boundary_paid (h : Hub F a y c X) : Paid (boundary a y c) 2 := by
  refine ⟨?_,card_le_two⟩
  intro t i
  rcases mem_insert.mp i with rfl | m
  · exact card_pair_eq_two_iff.mpr h.places.1
  rw [mem_singleton.mp m,card_pair_eq_two_iff.mpr h.places.2.2]

theorem Hub.desk (h : Hub F a y c X) (z : Central (star F y) a c X J R)
    (p : Paid L n) (q : J ⊆ L)
    (b : ∀ t ∈ mainGraph (star F y) a c X, Hits L (insert y t)) :
    Desk (star F y) y X (J ∪ R) (boundary a y c ∪ R ∪ L) (2+#R+n) :=
  h.pays z p q b h.boundary_paid (fun _ => mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _))

theorem Hub.normal (h : Hub F a y c X) (z : Central (star F y) a c X J R) :
    Desk (star F y) y X (J ∪ R)
      (boundary a y c ∪ R ∪ mainGraph (star F y) a c X)
      (2+#R+#(mainGraph (star F y) a c X)) :=
  h.desk z ⟨h.ordinary_forest.1,le_rfl⟩ z.inside (fun _ i => hit_paid i _)

theorem Hub.cheaper (h : Hub F a y c X) (z : Central (star F y) a c X J R)
    (e : a ∉ ground (star F y)) :
    Desk (star F y) y X (J ∪ R)
      ({{y,c}} ∪ R ∪ mainGraph (star F y) a c X)
      (1+#R+#(mainGraph (star F y) a c X)) :=
  h.pays z ⟨h.ordinary_forest.1,le_rfl⟩ z.inside (fun _ i => hit_paid i _)
    (Paid.one h.places.2.2) (fun m => False.elim (e m)) (mem_singleton_self _)

end Representatives.Positions.Forests.ApexProof
