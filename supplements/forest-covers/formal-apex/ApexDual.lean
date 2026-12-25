module

public import ApexExtra

/-! The two-centre test used throughout Section 6. Only the displayed local payments and a common reserve are needed. -/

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


def Services (G : Family α) (z : α) (M : Family α) (C : Row α) :=
  ∀ t ∈ G, z ∉ t → t ∈ M ∨ Meet C t

def Mixed (F : Family α) (x y : α) (C H : Row α) (E : Family α) :=
  ∀ d, ({x,y,d} : Row α) ∈ F → d ∈ C ∨ d ∈ H ∨ ({x,y} : Row α) ∈ E

omit [DecidableEq α] in
theorem Services.more (p : Services G z A C) (m : A ⊆ B) : Services G z B C :=
  fun _ i j => (p _ i j).imp (@m _) id

theorem Services.caught (p : Services (link F {x}) y A C) (i : t ∈ F)
    (j : x ∈ t) (k : y ∉ t) : Hits A t ∨ Hits (spokes x (C.erase x)) t := by
  have g := erase_link i j
  rw [←insert_erase j]
  exact (p _ g (fun h => k (mem_erase.mp h).2)).imp
    (fun m => hit_paid m x) (fun m => hit_spoke m (notMem_erase _ _))

theorem Mixed.caught (p : Mixed F x y C H E) (o : Sets 3 F) (e : x ≠ y)
    (i : t ∈ F) (j : x ∈ t) (k : y ∈ t) :
    Hits (spokes x (C.erase x)) t ∨ Hits (spokes y (H.erase y)) t ∨ Hits E t := by
  have w : y ∈ t.erase x := mem_erase.mpr ⟨e.symm,k⟩
  obtain ⟨d,a,b⟩ := in_edge (point_link_sets o x) (erase_link i j) w
  have g : ({x,y,d} : Row α) = t := by rw [←b,insert_erase j]
  have u : d ∈ t := g ▸ (by simp : d ∈ ({x,y,d} : Row α))
  rcases p d (g.symm ▸ i) with l | l | l
  · have f : d ≠ x := fun v => point_link_away F x (v ▸ a.right)
    exact .inl ⟨_,mem_spokes.mpr ⟨_,mem_erase.mpr ⟨f,l⟩,rfl⟩,
      insert_subset j (singleton_subset_iff.mpr u)⟩
  · exact .inr (.inl ⟨_,mem_spokes.mpr ⟨_,mem_erase.mpr ⟨a.1.symm,l⟩,rfl⟩,
      insert_subset k (singleton_subset_iff.mpr u)⟩)
  exact .inr (.inr ⟨_,l,insert_subset j (singleton_subset_iff.mpr k)⟩)

theorem clear_cones (o : Sets 2 J) (p : Sets 2 R) (n : x ≠ y)
    (i : y ∉ ground J) (j : x ∉ ground R) (u : Disjoint J R) :
    Clear (cone x J) (cone y R) := by
  intro t m l
  obtain ⟨r,k,rfl⟩ := mem_cone.mp m
  have g : y ∉ insert x r := fun f =>
    (mem_insert.mp f).elim n.symm fun z => i (in_ground k z)
  obtain ⟨s,h,q⟩ := covered_outside p g l
  have a : s ⊆ r := fun z b => (mem_insert.mp (q b)).resolve_left fun e =>
    j (e ▸ in_ground h b)
  have f := eq_of_subset_of_card_le a (by rw [o _ k,p _ h])
  exact disjoint_left.mp u k (f ▸ h)

variable {m' : ℕ}

theorem Hard.dual (o : Hard F) (d : x ≠ y) (p : Batch (link F {x}) J m)
    (q : Batch (link F {y}) R n) (v : Paid E m')
    (i : y ∉ ground J) (j : x ∉ ground R) (u : Disjoint J R)
    (l : 0 < m+n) (b : #C+#H+m' ≤ m+n)
    (s : Services (link F {x}) y (J ∪ R ∪ E) C)
    (t : Services (link F {y}) x (J ∪ R ∪ E) H)
    (r : Mixed F x y C H E) : False := by
  have a := p.pay o.size
  have e := q.pay o.size
  have sep := clear_cones a.pairs e.pairs d i j u
  apply o.block (p.pack.join q.pack o.size sep)
    (((a.join e).join v).join ((Paid.spokes_at x C).join (Paid.spokes_at y H))) l (by omega)
  intro w f k
  by_cases z : x ∈ w
  · by_cases g : y ∈ w
    · rcases r.caught o.size d f z g with h | h | h
      · exact h.mono (subset_union_left.trans subset_union_right)
      · exact h.mono (subset_union_right.trans subset_union_right)
      exact h.mono (subset_union_right.trans subset_union_left)
    rcases s.caught f z g with h | h
    · exact h.mono subset_union_left
    exact h.mono (subset_union_left.trans subset_union_right)
  by_cases g : y ∈ w
  · rcases t.caught f g z with h | h
    · exact h.mono subset_union_left
    exact h.mono (subset_union_right.trans subset_union_right)
  rcases touches_union.mp k with h | h
  · exact (covered_outside a.pairs z h).mono
      ((subset_union_left.trans subset_union_left).trans subset_union_left)
  exact (covered_outside e.pairs g h).mono
    ((subset_union_right.trans subset_union_left).trans subset_union_left)

end Representatives.Positions.Forests.ApexProof
