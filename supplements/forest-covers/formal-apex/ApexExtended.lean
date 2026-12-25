module

public import ApexRename

/-! The enlarged induced graph is a forest. Complete a matching while avoiding any specified point outside it. -/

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

variable {σ : α → α}

theorem Hub.no_second (h : Hub F a y c X) (m : x ∈ X) (q : Adj (star F y) x i) : i ∉ X :=
  h.out m (q.shift h.hard.size).right

theorem Routes.exceptional (r : Routes F a y c X Z H σ) :
    a ∉ extended (star F y) a c X H ∧ c ∉ extended (star F y) a c X H := by
  constructor
  · intro l
    exact (r.hub.avoid _ (r.sub ((mem_union.mp l).resolve_left (ordinary_first _ _ _ _)))).1 rfl
  intro l
  exact (r.hub.avoid _ (r.sub ((mem_union.mp l).resolve_left (ordinary_next _ _ _ _)))).2.2 rfl

theorem Routes.ordinary_of (r : Routes F a y c X Z H σ)
    (u : i ∈ extended (star F y) a c X H) (l : i ∉ X) :
    i ∈ ordinary (star F y) a c X :=
  (mem_union.mp u).resolve_right (fun k => l (r.sub k))

theorem Routes.rename_pair (r : Routes F a y c X Z H σ) (m : x ∈ H)
    (n : i ∈ extended (star F y) a c X H) (q : Adj (star F y) x i) :
    ({x,i} : Row α).image (rename H σ) ∈ reserve F a y c X := by
  have v : i ∉ H := fun j => r.hub.no_second (r.sub m) q (r.sub j)
  rw [image_insert,image_singleton,rename_move m,rename_fix v]
  exact (r.cross_edge m q).resolve_right (fun e => r.exceptional.1 (e ▸ n))

theorem Routes.forest (r : Routes F a y c X Z H σ) :
    Forest (induced (star F y) (extended (star F y) a c X H)) := by
  apply forest_into r.hub.forest (edge_sets r.hub.link.size (induced_sub _ _))
    (induced_ground _ _) r.injective
  intro t i
  obtain ⟨m,n⟩ := mem_induced.mp i
  obtain ⟨x,z,l,rfl⟩ := card_eq_two.mp (r.hub.link.size _ m)
  have ex := n (mem_insert_self _ _)
  have ez := n (mem_insert_of_mem (mem_singleton_self _))
  have p : Adj (star F y) x z := ⟨l,m⟩
  by_cases a₀ : x ∈ H
  · exact r.rename_pair a₀ ez p
  by_cases b₀ : z ∈ H
  · rw [pair_comm];exact r.rename_pair b₀ ex p.flip
  rw [image_insert,image_singleton,rename_fix a₀,rename_fix b₀]
  exact mem_union_left _ (p.restrict ((mem_union.mp ex).resolve_right a₀)
    ((mem_union.mp ez).resolve_right b₀)).2

theorem Routes.extend (r : Routes F a y c X Z H σ)
    (v : z ∉ extended (star F y) a c X H) :
    ∃ J R, Extension (star F y) (extended (star F y) a c X H) J R ∧
      z ∉ ground (J ∪ R) :=
  complete_matching r.hub.link.expands r.active r.forest v

end Representatives.Positions.Forests.ApexProof
