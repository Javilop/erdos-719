module

public import ApexExpose

/-! Strict expansion supplies a new matching with c unused on the odd ordinary path. -/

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


theorem Rigid.apex_edge (h : Rigid G) (v : a ∈ ground G)
    (s : I ⊆ ordinary G a c {x}) (q : Independent G I)
    (d : #(ordinary G a c {x}) + 1 = 2*#I) : ∃ z ∈ I, Adj G a z := by
  by_contra r
  let V := ordinary G a c {x}
  have ni : a ∉ I := fun m => ordinary_first _ _ _ _ (s m)
  have f : Independent G (insert a I) := by
    intro z i w j e
    rcases mem_insert.mp i with b | b <;> rcases mem_insert.mp j with l | l
    · exact e.1 (b.trans l.symm)
    · exact r ⟨_,l,b ▸ e⟩
    · exact r ⟨_,b,l ▸ e.flip⟩
    exact q _ b _ l e
  have b := h.expands _ (insert_subset v (s.trans sdiff_subset)) (insert_nonempty _ _) f
  have u : neighbours G (insert a I) ⊆ (V \ I) ∪ {c,x} := by
    intro z m
    obtain ⟨w,i,e⟩ := mem_neighbours.mp m
    have z' : z ∉ insert a I := fun j => f _ i _ j e
    rcases mem_union.mp (ground_split G a c {x} e.right) with j | j
    · exact mem_union_left _ (mem_sdiff.mpr ⟨j,fun k => z' (mem_insert_of_mem k)⟩)
    exact mem_union_right _ ((mem_insert.mp j).resolve_left (fun k => z' (mem_insert.mpr (.inl k))))
  have k := (card_le_card u).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl _) card_le_two))
  rw [card_insert_of_notMem ni] at b
  have := card_sdiff_add_card_eq_card s
  unfold V at k
  omega

theorem Hub.change_outer (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Extension (star F y) (ordinary (star F y) a c {x}) J R)
    (e : x ∉ ground (J ∪ R)) (u : #R = 1) :
    ∃ J' R', Extension (star F y) (ordinary (star F y) a c {x}) J' R' ∧
      x ∉ ground (J' ∪ R') ∧ c ∉ ground (J' ∪ R') := by
  let V := ordinary (star F y) a c {x}
  have l := h.tight_endpoint s p e
  obtain ⟨v,t⟩ := line_of_two_matchings h.ordinary_forest (induced_ground _ _) l
    p.left (h.endpoint_line s p e).1
  have n : #(ordinary (star F y) a c {x}) = 2*#J+1 := by rw [←p.balance,u]
  rw [n] at t
  obtain ⟨I,g,r,b,f⟩ := t.independent_side h.link.size
  obtain ⟨z,m,a'⟩ := h.link.apex_edge (h.apex_active s p e) g b (by omega)
  obtain ⟨K,w,free⟩ := f z m
  have g' : ground K ⊆ V := by
    intro i d
    obtain ⟨_,j,k⟩ := mem_ground.mp d
    exact induced_ground _ _ (in_ground (w.subset j) k)
  have az : a ∉ ground K := fun i => ordinary_first _ _ _ _ (g' i)
  have b' : Batch (star F y) K #J :=
    ⟨w.subset.trans (induced_sub _ _),w.matchset,w.count⟩
  have a₀ : a ∉ V := ordinary_first _ _ _ _
  have x₀ : x ∉ V := ordinary_missing _ _ _ (mem_singleton_self _)
  have c₀ : c ∉ V := ordinary_next _ _ _ _
  have z₀ := g m
  obtain ⟨xa,_,_⟩ := h.avoid _ (mem_singleton_self _)
  have b₀ := h.places.2.1
  refine ⟨K,{{z,a}},⟨w.subset,singleton_subset_iff.mpr a'.flip.2,?_,?_,?_,?_⟩,?_,?_⟩
  · intro _ i;exact ⟨z,z₀,a,a₀,(mem_singleton.mp i)⟩
  · rw [union_comm,singleton_union]
    exact (b'.more a'.flip free az).matchset
  · rw [w.count,card_singleton];exact n.symm
  · intro M i j;rw [w.count];exact p.maximum _ i j
  · have xz : x ≠ z := fun u => x₀ (u ▸ z₀)
    rw [ground_merge,ground_one]
    exact fun i => (mem_union.mp i).elim (fun k => x₀ (g' k)) (by simp [xz,xa])
  have cz : c ≠ z := fun u => c₀ (u ▸ z₀)
  rw [ground_merge,ground_one]
  exact fun i => (mem_union.mp i).elim (fun k => c₀ (g' k)) (by simp [cz,b₀.symm])

end Representatives.Positions.Forests.ApexProof
