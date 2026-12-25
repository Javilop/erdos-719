module

public import ApexCone

/-! The matching test gives a neighbourhood reduction on actual triples. The global assumption of a counterexample is made explicit. -/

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


structure Hard (F : Family α) : Prop where
  size : Sets 3 F
  some : F.Nonempty
  stuck : ¬Reduction 2 F

structure Rigid (G : Family α) : Prop where
  size : Sets 2 G
  some : G.Nonempty
  stuck : ¬Weak G

omit [DecidableEq α] in
theorem edge_sets (o : Sets 2 G) (s : J ⊆ G) : Sets 2 J := fun _ h => o _ (s h)

theorem union_sets (p : Sets n J) (q : Sets n R) : Sets n (J ∪ R) := by
  intro t m
  exact (mem_union.mp m).elim (p t) (q t)

theorem Weak.reduces (o : Sets 3 F) (h : Weak (link F {x})) : Reduction 2 F := by
  obtain ⟨J,a,b,d,C,e,k⟩ := h
  have p := edge_sets (point_link_sets o x) a
  refine ⟨cone x J,cone_under a,b.image _,d.cone_rows x,J ∪ spokes x (C.erase x),
    union_sets p (spoke_size (notMem_erase x C)),?_,?_⟩
  · rw [cone_size a]
    have w : #(spokes x (C.erase x)) ≤ #C := card_image_le.trans (card_le_card (erase_subset _ _))
    exact (card_union_le _ _).trans (by omega)
  intro t m l
  by_cases z : x ∈ t
  swap
  · exact (covered_outside p z l).mono subset_union_left
  have g : t.erase x ∈ link F {x} := by
    exact mem_point_link.mpr ⟨notMem_erase _ _,by rw [insert_erase z];exact m⟩
  by_cases q : t.erase x ∈ J
  · exact ⟨_,mem_union_left _ q,erase_subset _ _⟩
  obtain ⟨y,i,j⟩ := k _ g q (covered_inside (by rw [insert_erase z];exact l))
  have s := spoke_hit (show Meet (C.erase x) (t.erase x) from
    ⟨y,mem_erase.mpr ⟨(mem_erase.mp j).1,i⟩,j⟩) x
  rw [insert_erase z] at s
  exact s.mono subset_union_right

theorem Hard.point (h : Hard F) (m : x ∈ ground F) : Rigid (link F {x}) :=
  ⟨point_link_sets h.size x,point_link_active m,fun w => h.stuck (w.reduces h.size)⟩

end Representatives.Positions.Forests.ApexProof
