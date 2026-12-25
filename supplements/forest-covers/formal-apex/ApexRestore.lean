module

public import ApexChoice

/-! Recover one discarded match at a short path containing c. The recovered point can be an endpoint or the middle. -/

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

theorem Stage.spare (s : Stage F a y c X Z H σ J R)
    (p : Tight F a y c X Z H σ J R)
    (w : t ∈ reserve F a y c X) (m : c ∈ t) : t ∉ regular X a c J R := by
  intro i
  rcases s.main_or_extra i with j | j
  · exact (mem_main.mp j).2.2.1 m
  exact disjoint_left.mp p.unpaid j w

theorem Stage.cost_two (s : Stage F a y c X Z H σ J R) (u : H = ∅) (v : Z = ∅) (x : α) :
    baseCost X Z {x} a c J R x = 2 := by
  have n : x ∉ usedAt X (selected a c J R) := fun m => notMem_empty _ (u ▸ s.represented m)
  rw [baseCost,unit_no n,unit_no (show x ∉ Z by simp [v]),unit_yes (mem_singleton_self _)]

theorem Stage.restore_end (s : Stage F a y c X Z H σ J R)
    (p : Tight F a y c X Z H σ J R) (u : H = ∅) (v : Z = ∅) (m : x ∈ X)
    (h : Short (star F x) a y i j k) (d : c = j ∨ c = k)
    (f : ({x,i} : Row α) ∈ J ∪ R) : Issued F a y c X Z H σ J R {x} x := by
  have e := flip_mem h.reverse.inner_edge
  have z : c ∈ ({j,k} : Row α) := by simpa using d
  have l := s.spare p (s.hub.has_path m e) z
  have r : Tagged F a y X Z H σ (J ∪ R) {x} x {j,k} := by
    rw [pair_comm];exact Tagged.short h.reverse (by simp [v])
  apply Issued.of_spot h.at_end h.grants
    (Free.two (Safe.mixed (s.mixed_free m f)) (Safe.single (inside_iff.mp e).2.2 l))
    (by decide) (tags_two (Tagged.mixed f) r) Returnable.none (disjoint_empty_right _)
  rw [s.cost_two u v,card_empty]
  omega

theorem Stage.return_first (s : Stage F a y c X Z H σ J R) (v : Z = ∅)
    (m : x ∈ X) (h : Short (star F x) a y c j k) :
    Returnable F a y c X x {{c,j}} := by
  refine ⟨singleton_subset_iff.mpr h.inner_edge,disjoint_singleton_right.mpr ?_,?_⟩
  · exact fun i => (mem_main.mp i).2.2.1 (mem_insert_self _ _)
  intro z l d
  exact disjoint_singleton_right.mpr
    (s.routes.short_private m l d.symm (by simp [v]) (by simp [v]) h.inner_edge)

theorem Stage.restore_middle (s : Stage F a y c X Z H σ J R)
    (p : Tight F a y c X Z H σ J R) (u : H = ∅) (v : Z = ∅) (m : x ∈ X)
    (h : Short (star F x) a y c j k) (g : Adj (star F x) y j)
    (f : ({x,j} : Row α) ∈ J ∪ R) : Issued F a y c X Z H σ J R {x} x := by
  have l : ({a,c} : Row α) ∉ regular X a c J R := fun i =>
    s.extension.no_outside_pair s.routes.exceptional.1 s.routes.exceptional.2 (s.regular_sub i)
  have w : Disjoint (external X a c R) ({{c,j}} : Family α) :=
    p.unpaid.mono_right (singleton_subset_iff.mpr (s.hub.has_path m h.inner_edge))
  have b : ({{a,y},{y,c},{j,k}} : Family α) ⊆ grants F a y c x {{c,j}} := by
    refine insert_subset (mem_union_left _ (mem_insert_self _ _))
      (insert_subset (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
        (singleton_subset_iff.mpr (mem_union_right _
          (mem_sdiff.mpr ⟨flip_mem h.reverse.inner_edge,?_⟩))))
    intro q
    have := pair_ident.mp (mem_singleton.mp q)
    have := h.ends
    have := h.ij.1
    grind only
  apply Issued.of_spot (h.at_middle g) b
    (Free.two (Safe.mixed (s.mixed_free m f))
      (Safe.single (by simp [s.hub.places.1.symm,s.hub.places.2.2]) l))
    (by decide) (tags_two (Tagged.mixed f) (Tagged.apex h.begins)) (s.return_first v m h) w
  rw [s.cost_two u v,card_singleton]
  omega

end Representatives.Positions.Forests.ApexProof
