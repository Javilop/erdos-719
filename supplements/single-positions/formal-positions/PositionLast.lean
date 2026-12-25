module

public import PositionLocality

/-! One last face per single. The argument works after setting aside any specified family of pending rows. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

variable {assign : Row α → Part α}

def Satisfies (F : Family α) (S P : Parts α) (R C : Family α) (assign : Row α → Part α)
    (i : Part α) (A : Family α) :=
  ∀ x a, Kept F S P R C assign i x a → Hits A (spot i x a)

theorem Reserved.last_face (r : Reserved F S P C) (o : Product F S P)
    (s : Assignment F S P R assign) (m : i ∈ S) :
    ∃ B, Budget B 1 ∧ Satisfies F S P R C assign i B := by
  have f := o.single _ m
  by_cases d : ∃ x a, Kept F S P R C assign i x a
  swap
  · exact ⟨∅,⟨by simp [Faces],by simp⟩,fun _ _ h => False.elim (d ⟨_,_,h⟩)⟩
  obtain ⟨x,a,u⟩ := d
  by_cases q : ∃ y b, Kept F S P R C assign i y b ∧ x ≠ y
  · obtain ⟨y,b,t,n⟩ := q
    obtain rfl := r.equal_tips o s m u t n
    have l : a ∉ i.1 := fun k => u.1.fresh (mem_union_left _ k)
    refine ⟨_,Budget.one (insert_face f.left l),?_⟩
    intro z c v
    have g : a = c := by
      by_cases e : x = z
      · exact r.equal_tips o s m t v (by rw [←e];exact n.symm)
      exact r.equal_tips o s m u v e
    subst c
    exact ⟨_,mem_singleton_self _,insert_subset_insert _ (subset_insert _ _)⟩
  have l := disjoint_left.mp f.apart.symm u.1.dir
  refine ⟨_,Budget.one (insert_face f.left l),?_⟩
  intro z c v
  have g : x = z := by_contra fun ng => q ⟨_,_,v,ng⟩
  subst z
  exact ⟨_,mem_singleton_self _,subset_insert _ _⟩

theorem Reserved.finish (r : Reserved F S P C) (o : Product F S P)
    (s : Assignment F S P R assign)
    (e : ∀ i ∈ S, ∃ A ⊆ B, Satisfies F S P R C assign i A)
    (m : t ∈ F) (a : t ∉ R) : Hits (C ∪ B) t := by
  by_cases b : Hits C t
  · exact b.mono subset_union_left
  have p : Pending F S P t :=
    ⟨m,fun l => b (l.mono r.basic.singles),fun h => b (r.basic.blocks _ h)⟩
  obtain ⟨l,u⟩ := s.owner _ p a
  obtain ⟨x,y,h,w⟩ := p.locate o l u
  obtain ⟨_,d,g⟩ := e _ l
  have j : Kept F S P R C assign (assign t) x y := by
    refine ⟨h,?_,?_,?_⟩ <;> rw [←w]
    · exact a
    exact b
  rw [w]
  exact (g x y j).mono (d.trans subset_union_right)

theorem handle_pending (o : Product F S P) (h : Stable F S P) (s : Assignment F S P R assign) :
    ∃ C, Budget C (3 * (#S + #P)) ∧ ∀ t ∈ F, t ∉ R → Hits C t := by
  obtain ⟨A,b,r⟩ := reserve o h
  obtain ⟨B,d,e⟩ := Budget.fixed (f := Satisfies F S P R A assign) (V := S)
    (fun _ m => r.last_face o s m)
  exact ⟨_,(b.union d).grow (by omega),fun _ m => r.finish o s e m⟩

theorem handle_skipped (o : Product F S P) (R : Family α) :
    ∃ C, Budget C #R ∧ ∀ t ∈ F, t ∈ R → Hits C t := by
  have u : ∀ t ∈ R, ∃ A, Budget A 1 ∧ (t ∈ F → Hits A t) := by
    intro t _
    by_cases h : t ∈ F
    · obtain ⟨q,a,b⟩ := exists_subset_card_eq (show 3 ≤ #t by rw [o.size _ h];decide)
      exact ⟨_,Budget.one b,fun _ => ⟨_,mem_singleton_self _,a⟩⟩
    exact ⟨∅,⟨by simp [Faces],by simp⟩,fun i => False.elim (h i)⟩
  obtain ⟨C,c,d⟩ := Budget.fixed (f := fun t A => t ∈ F → Hits A t) u
  refine ⟨C,c.grow (by omega),?_⟩
  intro t m l
  obtain ⟨_,s,k⟩ := d _ l
  exact (k m).mono s

end Representatives.Positions
