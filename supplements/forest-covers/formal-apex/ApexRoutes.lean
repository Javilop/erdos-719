module

public import ApexSingle

/-! Choose the long leaves Z and a single short representative for each absent short middle. -/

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

def Absent (G : Family α) (c z : α) := z ∉ ground G ∧ z ≠ c

structure Routes (F : Family α) (a y c : α) (X Z H : Row α) (σ : α → α) : Prop where
  hub : Hub F a y c X
  longs : Z ⊆ X
  short : ∀ x ∈ X, x ∉ Z → ∃ i k, Short (star F x) a y i (σ x) k
  long : ∀ x ∈ Z, ∃ i j l w, Long (star F x) a y i j (σ x) l w
  chosen : H ⊆ X \ Z
  absent : ∀ x ∈ H, Absent (star F y) c (σ x)
  unique : Set.InjOn σ ↑H
  meets : ∀ x ∈ X, x ∉ Z → Absent (star F y) c (σ x) → σ x ∈ H.image σ

theorem Hub.routes (h : Hub F a y c X) : ∃ Z H σ, Routes F a y c X Z H σ := by
  let Z := X.filter fun x => ∃ i j k l w, Long (star F x) a y i j k l w
  have choose : ∀ x : α, ∃ z, (x ∈ X → x ∉ Z → ∃ i k, Short (star F x) a y i z k) ∧
      (x ∈ Z → ∃ i j l w, Long (star F x) a y i j z l w) := by
    intro x
    by_cases v : x ∈ Z
    · obtain ⟨i,j,k,l,w,r⟩ := (mem_filter.mp v).2
      exact ⟨k,fun _ n => False.elim (n v),fun _ => ⟨_,_,_,_,r⟩⟩
    by_cases u : x ∈ X
    swap
    · exact ⟨x,fun m => False.elim (u m),fun m => False.elim (v m)⟩
    obtain ⟨i,p⟩ := h.shapes _ u
    rcases p with ⟨j,k,g⟩ | ⟨j,k,l,w,g⟩
    · exact ⟨j,fun _ _ => ⟨_,_,g⟩,fun m => False.elim (v m)⟩
    exact False.elim (v (mem_filter.mpr ⟨u,i,j,k,l,w,g⟩))
  let f := fun x => Classical.choose (choose x)
  have pick := fun x => Classical.choose_spec (choose x)
  let A := (X \ Z).filter fun x => Absent (star F y) c (f x)
  have s : Set.SurjOn f ↑A ↑(A.image f) := by
    rw [coe_image];exact Set.surjOn_image _ _
  obtain ⟨H,j,k,l⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ s
  refine ⟨Z,H,f,h,filter_subset _ _,fun i => (pick i).1,fun i => (pick i).2,
    fun _ m => (mem_filter.mp (j m)).1,fun _ m => (mem_filter.mp (j m)).2,k,?_⟩
  intro x i m u
  rw [l]
  exact mem_image_of_mem f (mem_filter.mpr ⟨mem_sdiff.mpr ⟨i,m⟩,u⟩)

theorem Routes.sub (r : Routes F a y c X Z H σ) : H ⊆ X := r.chosen.trans sdiff_subset

theorem Routes.marked (r : Routes F a y c X Z H σ) (m : x ∈ H) :
    ∃ i k, Short (star F x) a y i (σ x) k :=
  r.short _ (r.sub m) (mem_sdiff.mp (r.chosen m)).2

theorem Routes.small (r : Routes F a y c X Z H σ) (v : X ⊆ H) : Z = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z m
  exact (mem_sdiff.mp (r.chosen (v (r.longs m)))).2 m

def extended (G : Family α) (a c : α) (X H : Row α) :=
  ordinary G a c X ∪ H

theorem Routes.extended_size (r : Routes F a y c X Z H σ) :
    #(extended (star F y) a c X H) = #(ordinary (star F y) a c X) + #H :=
  card_union_of_disjoint (disjoint_left.mpr fun _ m n => (mem_ordinary.mp m).2.2.2 (r.sub n))

theorem Routes.active (r : Routes F a y c X Z H σ) :
    extended (star F y) a c X H ⊆ ground (star F y) :=
  union_subset sdiff_subset (fun _ m => r.hub.at_y (r.sub m))

end Representatives.Positions.Forests.ApexProof
