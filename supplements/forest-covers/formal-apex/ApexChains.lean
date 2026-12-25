module

public import ApexLine

/-! An acyclic union of two matchings with one fewer edge than vertex is a path. Start at a prescribed leaf. -/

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

variable {v₀ : ℕ → α} {i₀ j₀ k₀ l₀ : ℕ}

theorem Matching.limited (m : Matching J) (x : α) : #(uses J x) ≤ 1 := by
  apply card_le_one.mpr
  intro t i u j
  obtain ⟨a,b⟩ := mem_uses.mp i
  obtain ⟨c,d⟩ := mem_uses.mp j
  exact m.equal a c b d

theorem two_matchings (a : Matching J) (b : Matching (D \ J)) (x : α) :
    #(uses D x) ≤ 2 := by
  have p : uses D x ⊆ uses J x ∪ uses (D \ J) x := by
    intro t h
    obtain ⟨i,j⟩ := mem_uses.mp h
    by_cases q : t ∈ J
    · exact mem_union_left _ (mem_uses.mpr ⟨q,j⟩)
    exact mem_union_right _ (mem_uses.mpr ⟨mem_sdiff.mpr ⟨i,q⟩,j⟩)
  exact (card_le_card p).trans ((card_union_le _ _).trans (Nat.add_le_add (a.limited x) (b.limited x)))

theorem line_cons (d : Line (D.erase t) (V.erase x) #(V.erase x) v₀)
    (p : x ∈ V) (b : #D + 1 = #V) (a : ({x,v₀ 0} : Row α) ∈ D) :
    ∃ v, Line D V #V v ∧ v 0 = x := by
  let v : ℕ → α := fun i => Nat.casesOn i x v₀
  have count := card_erase_add_one p
  refine ⟨v,⟨rfl,b,?_,?_,?_⟩,rfl⟩
  · intro i h
    cases i with
    | zero => exact p
    | succ i => exact (mem_erase.mp (d.on i (by omega))).2
  · intro i h j k e
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact False.elim ((mem_erase.mp (d.on j (by omega))).1 e.symm)
    | succ i =>
      cases j with
      | zero => exact False.elim ((mem_erase.mp (d.on i (by omega))).1 e)
      | succ j => exact congrArg Nat.succ (d.inj i (by omega) j (by omega) e)
  intro i h
  cases i with
  | zero => exact a
  | succ i => exact (mem_erase.mp (d.edge i (by omega))).2

theorem line_from (d : Forest D) (p : ground D ⊆ V) (b : #D + 1 = #V)
    (a : ∀ y, #(uses D y) ≤ 2) (l : x ∈ V) (q : #(uses D x) ≤ 1) :
    ∃ v, Line D V #V v ∧ v 0 = x := by
  induction D using Finset.strongInductionOn generalizing V x with
  | _ D ih =>
    by_cases h : D.Nonempty
    swap
    · have f := not_nonempty_iff_eq_empty.mp h
      rw [f,card_empty] at b
      exact ⟨fun _ => x,⟨rfl,by rw [f,card_empty,b],fun _ _ => l,
        fun _ _ _ _ _ => by omega,fun _ n => False.elim (by omega)⟩,rfl⟩
    have e := d.2 D (Subset.refl _) h
    rw [values_id] at e
    have g : ground D = V := eq_of_subset_of_card_le p (by omega)
    obtain ⟨t,i,j⟩ := mem_ground.mp (show x ∈ ground D by rw [g];exact l)
    obtain ⟨y,k,rfl⟩ := in_edge d.1 i j
    let B := D.erase {x,y}
    have r : B ⊆ D := erase_subset _ _
    have w : ground B ⊆ V.erase x := by
      intro z m
      obtain ⟨t,c,f⟩ := mem_ground.mp m
      obtain ⟨n,u⟩ := mem_erase.mp c
      refine mem_erase.mpr ⟨?_,p (in_ground u f)⟩
      intro eq
      exact n (card_le_one.mp q _ (mem_uses.mpr ⟨u,eq ▸ f⟩) _ (mem_uses.mpr ⟨i,j⟩))
    have z : #B+1 = #(V.erase x) := by
      have c : #B+1 = #D := card_erase_add_one i
      have := card_erase_add_one l
      omega
    have m : ∀ t, #(uses B t) ≤ 2 := by
      intro t
      apply le_trans _ (a t)
      exact card_le_card (filter_subset_filter _ r)
    have c : #(uses B y) ≤ 1 := by
      have s : uses B y ⊆ (uses D y).erase {x,y} := by
        intro u t
        obtain ⟨f,g⟩ := mem_uses.mp t
        exact mem_erase.mpr ⟨(mem_erase.mp f).1,mem_uses.mpr ⟨r f,g⟩⟩
      have v : ({x,y} : Row α) ∈ uses D y :=
        mem_uses.mpr ⟨i,mem_insert_of_mem (mem_singleton_self _)⟩
      have := card_erase_add_one v
      have := a y
      exact (card_le_card s).trans (by omega)
    obtain ⟨v,t,f⟩ := ih B (erase_ssubset i) (d.shrink r) w z m
      (mem_erase.mpr ⟨k.1.symm,p k.right⟩) c
    exact line_cons t l b (by rw [f];exact i)

end Representatives.Positions.Forests.ApexProof
