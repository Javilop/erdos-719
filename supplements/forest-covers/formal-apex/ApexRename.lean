module

public import ApexAvailable

/-! An injective vertex renaming into a forest preserves acyclicity. The marked points map to the absent short middles. -/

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

theorem image_compare (p : Set.InjOn σ ↑V) (u : t ⊆ V) (w : s ⊆ V)
    (e : t.image σ = s.image σ) : t ⊆ s := by
  intro z m
  have g : σ z ∈ s.image σ := by rw [←e];exact mem_image_of_mem _ m
  obtain ⟨y,i,n⟩ := mem_image.mp g
  exact p (w i) (u m) n ▸ i

theorem forest_into (p : Forest D) (q : Sets 2 T) (v : ground T ⊆ V)
    (f : Set.InjOn σ ↑V) (h : ∀ t ∈ T, t.image σ ∈ D) : Forest T := by
  refine ⟨q,?_⟩
  intro K i j
  rw [values_id]
  let g := fun t : Row α => t.image σ
  have u : K.image g ⊆ D := image_subset_iff.mpr (fun _ m => h _ (i m))
  have a : Set.InjOn g ↑K := by
    intro t m s n e
    have m' := (in_ground (i m)).trans v
    have n' := (in_ground (i n)).trans v
    exact Subset.antisymm (image_compare f m' n' e) (image_compare f n' m' e.symm)
  have w : ground (K.image g) ⊆ (ground K).image σ := by
    intro z b
    obtain ⟨_,m,n⟩ := mem_ground.mp b
    obtain ⟨_,l,rfl⟩ := mem_image.mp m
    obtain ⟨x,c,e⟩ := mem_image.mp n
    exact mem_image.mpr ⟨x,in_ground l c,e⟩
  have r := p.2 _ u (j.image g)
  rw [values_id,card_image_of_injOn a] at r
  exact r.trans_le ((card_le_card w).trans card_image_le)

def rename (H : Row α) (σ : α → α) (x : α) := if x ∈ H then σ x else x

theorem rename_fix (v : x ∉ H) : rename H σ x = x := ite_eq_right v

theorem rename_move (v : x ∈ H) : rename H σ x = σ x := ite_eq_left v

theorem Routes.injective (r : Routes F a y c X Z H σ) :
    Set.InjOn (rename H σ) ↑(extended (star F y) a c X H) := by
  intro i m j n e
  by_cases u : i ∈ H
  · rw [rename_move u] at e
    by_cases v : j ∈ H
    · rw [rename_move v] at e;exact r.unique u v e
    rw [rename_fix v] at e
    exact False.elim ((r.absent _ u).1 (e ▸ r.active n))
  rw [rename_fix u] at e
  by_cases v : j ∈ H
  · rw [rename_move v] at e
    exact False.elim ((r.absent _ v).1 (e ▸ r.active m))
  rw [rename_fix v] at e
  exact e

theorem Routes.cross_edge (r : Routes F a y c X Z H σ)
    (m : x ∈ H) (q : Adj (star F y) x i) :
    ({σ x,i} : Row α) ∈ reserve F a y c X ∨ i = a := by
  obtain ⟨j,k,s⟩ := r.marked m
  have u := q.shift r.hub.hard.size
  rcases s.points u.right with g | g | g | g | g
  · exact .inr g
  · exact False.elim (u.1.symm g)
  · subst i;exact .inl (flip_mem (r.hub.has_path (r.sub m) s.inner_edge))
  · exact False.elim ((r.absent _ m).1 (g ▸ q.right))
  subst i;exact .inl (flip_mem (r.hub.has_path (r.sub m) s.reverse.inner_edge))

end Representatives.Positions.Forests.ApexProof
