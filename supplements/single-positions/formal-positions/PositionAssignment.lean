module

public import PositionLast
public import RepApplication

/-! Theorem 4. A compatible assignment can include reciprocal rows. Skipping any specified rows adds at most one face per skipped row. -/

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

theorem assigned_cover (o : Product F S P) (h : Stable F S P) (s : Assignment F S P R assign) :
    ∃ C, Covers F C ∧ #C ≤ 3 * (#S + #P) + #R := by
  obtain ⟨A,b,u⟩ := handle_pending o h s
  obtain ⟨B,c,v⟩ := handle_skipped o R
  have d := b.union c
  refine ⟨_,⟨d.1,?_⟩,d.2⟩
  intro t m
  by_cases a : t ∈ R
  · exact (v t m a).mono subset_union_right
  exact (u t m a).mono subset_union_left

theorem assigned_alternative (o : Product F S P) (s : Assignment F S P ∅ assign) :
    FullOutcome F (#S + #P) := by
  rcases stable_or_gain o with h | h
  · have a := assigned_cover o h s
    rw [card_empty,Nat.add_zero] at a
    exact .inr a
  exact .inl h

theorem maximum_stable (o : Product F S P) (n : #S + #P = packingNumber F) : Stable F S P := by
  intro I J A h
  obtain ⟨_,s,d,e⟩ := h.realize o
  have := packing_le s d
  omega

theorem assigned_bound (o : Product F S P) (s : Assignment F S P R assign)
    (n : #S + #P = packingNumber F) : coverNumber F ≤ 3 * packingNumber F + #R := by
  obtain ⟨_,c,d⟩ := assigned_cover o (maximum_stable o n) s
  rw [n] at d
  exact (cover_le c).trans d

def Waiting (F A : Family α) (J : Parts α) (mark : Row α → Row α) (t : Row α) :=
  t ∈ F ∧ (∀ u ∈ A, ∀ x ∈ mark u, ¬ insert x (u \ mark u) ⊆ t) ∧
  ¬∃ g ∈ J, Touch t g.1 ∧ Touch t g.2

def Joinable (J : Parts α) (t u : Row α) :=
  Touch t u ∨ ∃ g ∈ J, (Touch t g.1 ∧ Touch u g.2) ∨ (Touch t g.2 ∧ Touch u g.1)

structure RowAssignment (F A : Family α) (J : Parts α) (mark : Row α → Row α)
    (pick : Row α → Row α) : Prop where
  chosen : ∀ t, Waiting F A J mark t → pick t ∈ A ∧ Touch t (pick t)
  agrees : ∀ t u, Waiting F A J mark t → Waiting F A J mark u →
    pick t = pick u → Joinable J t u

theorem waiting_iff (p : Input F A J) :
    Waiting F A J mark t ↔ Pending F (marked A mark) (foldAll J) t := by
  rw [Waiting,Pending,p.blocked]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · rintro a ⟨q,h,l⟩
    obtain ⟨i,b,c⟩ := mem_biUnion.mp h
    obtain ⟨u,j,rfl⟩ := mem_image.mp b
    obtain ⟨x,d,rfl⟩ := mem_image.mp c
    exact a _ j _ d l
  exact fun q u i x d e => q ⟨_,mem_pre (mem_image_of_mem (position mark) i) d,e⟩

theorem joinable_iff (p : Input F A J) : Joinable J t u ↔ Compatible (foldAll J) t u := by
  rw [Joinable,Compatible]
  apply or_congr_right
  constructor
  · rintro ⟨g,i,d⟩
    obtain ⟨x,y,n,e,s,l⟩ := (p.pair _ i).shape p.size
    rcases d with d | d
    · exact ⟨_,mem_image_of_mem _ i,x,by rw [e];simp,y,by rw [e];simp,n,
        by rw [s];exact d.1,by rw [l];exact d.2⟩
    exact ⟨_,mem_image_of_mem _ i,y,by rw [e];simp,x,by rw [e];simp,n.symm,
      by rw [l];exact d.1,by rw [s];exact d.2⟩
  rintro ⟨g,l,x,a,y,b,d,e,f⟩
  obtain ⟨h,i,rfl⟩ := mem_image.mp l
  obtain ⟨u',v',_,w,c,k⟩ := (p.pair _ i).shape p.size
  rcases order_pair d ((near_two a b d ((p.pair _ i).encode p.size).ends).symm.trans w)
    with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨h,i,.inl ⟨c ▸ e,k ▸ f⟩⟩
  exact ⟨h,i,.inr ⟨k ▸ e,c ▸ f⟩⟩

end Representatives.Positions
