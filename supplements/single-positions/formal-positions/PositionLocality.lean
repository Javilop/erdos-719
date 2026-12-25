module

public import PositionPending

/-! Locality in the three-head case. A second contacted single would have to own the tip and the direction, but that direction cannot belong to its representative. -/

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

theorem Tip.touches (h : Tip F S P i x a) (l : Single F i) :
    Touch (spot i x a) (owner i) :=
  touch_sub (insert_face l.left (disjoint_left.mp l.apart.symm h.dir)) (subset_insert _ _)
    (insert_subset (mem_union_right _ h.dir) subset_union_left)

theorem Tip.local_at_label (h : Tip F S P i x a) (o : Product F S P) (m : i ∈ S)
    (k : g ∈ P) (v : Label S g) (e : i.2 = g.2) (l : a ∈ g.1) : AtTip F S P i x a := by
  refine ⟨h.dir,h.fresh,h.row.1,?_,h.row.2.2⟩
  intro j u n
  apply not_touch.mp
  intro r
  have t := near_of_miss o m (h.touches (o.single _ m)) h.row.2.1
  have w := near_of_miss o u r h.row.2.1
  have q := (double_contact o m u n.symm h.row.1 t w).2
  have c : a ∈ i.1 ∪ j.1 := by rw [←q];exact mem_insert_self _ _
  have f : a ∈ j.1 :=
    (mem_union.mp c).resolve_left (fun d => h.fresh (mem_union_left _ d))
  have b : j ∈ members S g := mem_members.mpr ⟨u,_,mem_inter.mpr ⟨f,l⟩⟩
  rw [←v.all o k] at b
  have d := (mem_heads.mp b).2
  have z : x ∈ i.1 ∪ j.1 := by rw [←q];exact mem_insert_of_mem (mem_insert_self _ _)
  have xi := disjoint_left.mp (o.single _ m).apart.symm h.dir
  have xj : x ∈ j.2 := by rw [d,←e];exact h.dir
  exact disjoint_left.mp (o.single _ u).apart ((mem_union.mp z).resolve_left xi) xj

theorem Reserved.payment (r : Reserved F S P C) (o : Product F S P) (m : i ∈ S)
    (u : Tip F S P i x a) (v : Tip F S P i y b) (d : x ≠ y) (e : a ≠ b)
    (p : Compatible P (spot i x a) (spot i y b)) : Paid C i {a,b} := by
  have w := p.resolve_left (not_touch.mpr (u.single.apart v.single (o.single _ m) d e))
  obtain ⟨g,k,_,_,l⟩ := w.clash o u.row v.row
  have q := l.forms (single_restriction o m) (mem_singleton_self _) k u.single v.single d e
  have f := r.dense _ k
  rcases q with t | ⟨i',h,z⟩
  · exact f.1.2 _ m _ (.inl t)
  by_cases a₀ : Label S g
  · have a₁ : a ∈ g.1 := (mem_sdiff.mp (show a ∈ g.1 \ i.1 by rw [←z];simp)).1
    have b₁ : b ∈ g.1 := (mem_sdiff.mp (show b ∈ g.1 \ i.1 by rw [←z];simp)).1
    exact r.basic.paid _ m _ ⟨x,y,a,b,u.local_at_label o m k a₀ i' a₁,
      v.local_at_label o m k a₀ i' b₁,d,e,rfl⟩
  rw [z]
  exact f.2 a₀ _ (mem_heads.mpr ⟨mem_members.mpr ⟨m,h⟩,i'⟩)

def Kept (F : Family α) (S P : Parts α) (R C : Family α) (assign : Row α → Part α)
    (i : Part α) (x a : α) :=
  Tip F S P i x a ∧ spot i x a ∉ R ∧ assign (spot i x a) = i ∧ ¬Hits C (spot i x a)

theorem Reserved.equal_tips (r : Reserved F S P C) (o : Product F S P)
    (s : Assignment F S P R assign) (m : i ∈ S)
    (u : Kept F S P R C assign i x a) (v : Kept F S P R C assign i y b)
    (d : x ≠ y) : a = b := by
  by_contra ng
  have p := s.agree _ _ u.1.row u.2.1 v.1.row v.2.1 (u.2.2.1.trans v.2.2.1.symm)
  obtain ⟨w,j,l⟩ := r.payment o m u.1 v.1 d ng p
  rw [mem_insert,mem_singleton] at j
  rcases j with rfl | rfl
  · exact u.2.2.2 ⟨_,l,insert_subset_insert _ (subset_insert _ _)⟩
  exact v.2.2.2 ⟨_,l,insert_subset_insert _ (subset_insert _ _)⟩

end Representatives.Positions
