module

public import ApexEquality

/-! An unmatched short leaf. One of the two opposite orientations is always compatible with the matching at y. -/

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

theorem Matching.orient (h : Matching Q) (v : i ≠ k) (t : a ≠ j) :
    (({i,j} : Row α) ∉ Q ∧ ({a,k} : Row α) ∉ Q) ∨
    (({k,j} : Row α) ∉ Q ∧ ({a,i} : Row α) ∉ Q) := by
  by_cases e : ({i,j} : Row α) ∈ Q
  · exact .inr ⟨h.reject e v,h.reject (flip_mem e) t.symm⟩
  by_cases f : ({a,k} : Row α) ∈ Q
  · exact .inr ⟨fun u => h.reject f t (flip_mem u),fun u => h.reject (flip_mem f) v.symm (flip_mem u)⟩
  exact .inl ⟨e,f⟩

theorem unit_yes (h : x ∈ S) : unitAt S x = 1 := ite_eq_left h

theorem unit_no (h : x ∉ S) : unitAt S x = 0 := ite_eq_right h

theorem inside_grant (h : t ∈ inside (star F x) a y) :
    t ∈ grants F a y c x ∅ :=
  mem_union_right _ (mem_sdiff.mpr ⟨h,notMem_empty _⟩)

theorem Short.grants (h : Short (star F x) a y i j k) :
    ({{i,j},{j,k}} : Family α) ⊆ grants F a y c x ∅ :=
  insert_subset (inside_grant h.inner_edge)
    (singleton_subset_iff.mpr (inside_grant (flip_mem h.reverse.inner_edge)))

theorem Stage.ordinary_short (_s : Stage F a y c X Z H σ J R)
    (h : Short (star F x) a y i j k) (v : x ∉ Z)
    (n : x ∉ usedAt X (selected a c J R)) (u : x ∉ P₀)
    (w : ({i,j} : Row α) ∉ regular X a c J R)
    (g : ({a,k} : Row α) ∉ regular X a c J R) :
    Issued F a y c X Z H σ J R P₀ x := by
  obtain ⟨ay,_,_,_,yi,yj,yk,_,_,_⟩ := h.order
  apply Issued.of_spot h.basic h.grants
    (Free.two (Safe.single (by simp [yi,yj]) w) (Safe.single (by simp [ay.symm,yk]) g))
    (by decide) (tags_two (Tagged.short h v) (Tagged.apex h.reverse.begins))
    Returnable.none (disjoint_empty_right _)
  rw [baseCost,unit_no n,unit_no u,unit_no v,card_empty]
  omega

theorem Stage.unmatched_short (s : Stage F a y c X Z H σ J R)
    (m : x ∈ X) (v : x ∉ Z) (n : x ∉ usedAt X (selected a c J R)) (u : x ∉ P₀) :
    Issued F a y c X Z H σ J R P₀ x := by
  obtain ⟨i,k,h⟩ := s.routes.short _ m v
  obtain ⟨_,_,aj,_,_,_,_,_,_,_⟩ := h.order
  have p := s.matching.shrink (clear_sub X _)
  rcases p.orient h.ends aj with k | k
  · exact s.ordinary_short h v n u k.1 k.2
  exact s.ordinary_short h.reverse v n u k.1 k.2

end Representatives.Positions.Forests.ApexProof
