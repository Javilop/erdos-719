module

public import PositionBroad

/-! Pay all ordinary heads, including at a prescribed helper. The original injectivity proof keeps the prescribed bill unique. -/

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

variable {v₁ v₂ : Job α} {Z : Finset (Job α)}

theorem dense_ordinary (o : Product F S P) (r : g ∈ regular F S P) :
    ∃ C, Budget C 2 ∧ Dense F S P g C := by
  obtain ⟨h,_,p⟩ := mem_regular.mp r
  by_cases a : Label S g
  · obtain ⟨C,c,d,e,b⟩ := ordinary o h p
    exact ⟨C,⟨c,d⟩,Dense.labelled ⟨e,b⟩ a⟩
  have b : #(heads S g) ≤ 2 := by
    have := o.heads_bound h
    unfold Label at a
    omega
  by_cases d : BaseFree S g
  swap
  · unfold BaseFree at d
    push Not at d
    obtain ⟨i,m,l⟩ := d
    exact dense_base o h m l
  have q := o.pair _ h
  by_cases t : #(heads S g) = 2
  · obtain ⟨i,j,n,e⟩ := card_eq_two.mp t
    have l : i ∈ heads S g := by rw [e];simp
    have m : j ∈ heads S g := by rw [e];simp
    obtain ⟨u,v,w⟩ := any_head o h l
    obtain ⟨f,c,k⟩ := any_head o h m
    refine ⟨_,Budget.two v c,Dense.free (two_heads o l m n _) d ?_⟩
    intro z y
    rw [e,mem_insert,mem_singleton] at y
    rcases y with rfl | rfl
    · exact w _ (mem_insert_self _ _)
    exact k _ (by simp)
  have f : ∃ a ∈ g.1, ∀ i ∈ heads S g, a ∈ i.1 := by
    by_cases v : (heads S g).Nonempty
    · obtain ⟨i,l⟩ := v
      obtain ⟨x,m,e⟩ := anchor (mem_heads.mp l).1
      refine ⟨_,m,?_⟩
      intro j u
      rw [card_le_one.mp (by omega : #(heads S g) ≤ 1) j u i l]
      exact e
    obtain ⟨x,m⟩ := q.has_core
    exact ⟨_,m,fun _ l => False.elim (v ⟨_,l⟩)⟩
  obtain ⟨x,i,j⟩ := f
  obtain ⟨y,k⟩ := q.has_end
  obtain ⟨_,c,u,v,_⟩ := unique_head_payment o h i k j
  exact ⟨_,c,Dense.free u d v⟩

theorem dense_helper (o : Product F S P) (p : Valid F S P v₁) :
    ∃ C, Budget C 2 ∧ Dense F S P v₁.help C ∧ bill v₁ ∈ C := by
  cases h : v₁.kind with
  | false =>
    have u := p.one h
    obtain ⟨z,m,f,s,d⟩ := p.primary_data o u
    have e : v₁.A ∈ v₁.help.2 := by rw [u.1];simp
    obtain ⟨C,c,i,j,l⟩ := unique_head_payment o p.help m e d
    exact ⟨C,c,Dense.free i s j,by rwa [p.primary_bill h f]⟩
  | true =>
    obtain ⟨_,c,d,e⟩ := p.secondary_done o h
    exact ⟨_,c,⟨d,fun _ _ l => False.elim (p.no_head o (p.two h) l)⟩,e⟩

def BroadBuy (F : Family α) (S P : Parts α) (Z : Finset (Job α)) (g : Part α) (C : Family α) :=
  Dense F S P g C ∧ ∀ w ∈ Z, w.help = g → bill w ∈ C

theorem dense_purchase (o : Product F S P) (s : Stable F S P) (p : Plan F S P Z)
    (r : g ∈ regular F S P) : ∃ C, Budget C 2 ∧ BroadBuy F S P Z g C := by
  by_cases e : ∃ w ∈ Z, w.help = g
  · obtain ⟨w,i,rfl⟩ := e
    obtain ⟨_,c,d,l⟩ := dense_helper o (p.valid _ i)
    refine ⟨_,c,d,?_⟩
    intro v j h
    rw [p.helper_injective o s j i h]
    exact l
  obtain ⟨_,c,d⟩ := dense_ordinary o r
  exact ⟨_,c,d,fun _ i j => False.elim (e ⟨_,i,j⟩)⟩

end Representatives.Positions
