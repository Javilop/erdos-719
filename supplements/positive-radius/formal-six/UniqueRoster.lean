module

public import UniqueDivision
import all PrivateDirections

/-! Finite lists of representatives paired with private choices. Their score counts ordered contacts, including one diagonal term per position. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


abbrev Entry (α : Type*) := Row α × Row α
abbrev Roster (α : Type*) := Finset (Entry α)

def rows (s : Roster α) := s.image Prod.fst

def Proper (F : Piece α) (s : Roster α) :=
  ∀ e ∈ s, e.1 ∈ F ∧ e.2 ∈ F ∧ e.1 ≠ e.2 ∧ Touch 4 e.1 e.2

structure Valid (F : Piece α) (s : Roster α) : Prop where
  good : Proper F s
  apart : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → Avoid 4 e.1 f.1
  alone : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → Avoid 4 e.2 f.1

def meet (s : Roster α) :=
  (s ×ˢ s).filter fun z => Touch 4 z.1.2 z.2.2

def score (s : Roster α) := #(meet s)

def initial (Y : Scene 4 F M) (I : Piece α) := I.image fun u => (u,Y.P u)

variable {s₁ s₂ : Roster α} {e₁ e₂ : Entry α}

theorem mem_rows : u ∈ rows s₁ ↔ ∃ e ∈ s₁, e.1 = u := mem_image

theorem mem_meet : (e₁,e₂) ∈ meet s₁ ↔ e₁ ∈ s₁ ∧ e₂ ∈ s₁ ∧ Touch 4 e₁.2 e₂.2 := by
  simp only [meet,mem_filter,mem_product,and_assoc]

theorem Valid.sub (a : Valid F s₁) : rows s₁ ⊆ F := by
  intro u e
  obtain ⟨j,h,rfl⟩ := mem_rows.mp e
  exact (a.good _ h).1

theorem Valid.pk (a : Valid F s₁) : Packing 4 (rows s₁) := by
  intro u i v j n
  obtain ⟨e,h,rfl⟩ := mem_rows.mp i
  obtain ⟨f,g,rfl⟩ := mem_rows.mp j
  exact a.apart _ h _ g (fun z => n (congrArg Prod.fst z))

theorem Valid.injective (a : Valid F s₁) (h : ∀ u ∈ F, #u = 4) (e : e₁ ∈ s₁) (f : e₂ ∈ s₁)
    (d : e₁.1 = e₂.1) : e₁ = e₂ :=
  by_contra fun ng => avoids_ne (h _ (a.good _ e).1) (a.apart _ e _ f ng) d

theorem Valid.count (a : Valid F s₁) (h : ∀ u ∈ F, #u = 4) : #(rows s₁) = #s₁ :=
  card_image_of_injOn fun _ e _ f => a.injective h e f

theorem Valid.private_row (a : Valid F s₁) (h : ∀ u ∈ F, #u = 4) (e : e₁ ∈ s₁) :
    Private 4 F (rows s₁) e₁.1 e₁.2 := by
  obtain ⟨_,i,n,x⟩ := a.good _ e
  refine ⟨i,?_,x,?_⟩
  · intro j
    obtain ⟨d,f,g⟩ := mem_rows.mp j
    exact avoids_ne (h _ i) (a.alone _ e _ f (fun l =>
      n ((congrArg Prod.fst l).trans g))) g.symm
  intro v j d
  obtain ⟨r,f,rfl⟩ := mem_rows.mp j
  exact a.alone _ e _ f (fun g => d (congrArg Prod.fst g.symm))

theorem mem_initial {Y : Scene 4 F M} :
    e₁ ∈ initial Y I ↔ e₁.1 ∈ I ∧ e₁.2 = Y.P e₁.1 := by
  constructor
  · intro a
    obtain ⟨u,i,rfl⟩ := mem_image.mp a
    exact ⟨i,rfl⟩
  rintro ⟨a,b⟩
  exact mem_image.mpr ⟨_,a,Prod.ext rfl b.symm⟩

theorem initial_mem {Y : Scene 4 F M} (e : u ∈ I) : (u,Y.P u) ∈ initial Y I :=
  mem_initial.mpr ⟨e,rfl⟩

theorem initial_rows (Y : Scene 4 F M) (I : Piece α) : rows (initial Y I) = I := by
  ext u
  rw [mem_rows]
  exact ⟨fun ⟨e,h,f⟩ => f ▸ (mem_initial.mp h).1,fun h => ⟨_,initial_mem h,rfl⟩⟩

theorem initial_count (Y : Scene 4 F M) (I : Piece α) : #(initial Y I) = #I :=
  card_image_of_injOn fun _ _ _ _ e => congrArg Prod.fst e

theorem initial_valid (o : Opt F M) (Y : Scene 4 F M) (s : I ⊆ M) : Valid F (initial Y I) := by
  have g : ∀ e ∈ initial Y I, Private 4 F M e.1 e.2 := by
    intro e h
    obtain ⟨i,f⟩ := mem_initial.mp h
    rw [f]
    exact (Y.good _ (o.singles_eq.symm ▸ s i)).1
  have no : ∀ e ∈ initial Y I, ∀ f ∈ initial Y I, e ≠ f → e.1 ≠ f.1 := by
    intro e i f j n d
    exact n (Prod.ext d (by rw [(mem_initial.mp i).2,(mem_initial.mp j).2,d]))
  refine ⟨fun e i => ?_,fun e i f j n => ?_,fun e i f j n => ?_⟩
  · have m := s (mem_initial.mp i).1
    exact ⟨o.sub m,(g _ i).1,(private_ne_any m (g _ i)),(g _ i).2.2.1⟩
  · exact o.pk _ (s (mem_initial.mp i).1) _ (s (mem_initial.mp j).1) (no _ i _ j n)
  exact (g _ i).2.2.2 _ (s (mem_initial.mp j).1) (no _ i _ j n).symm

end PrivateCover.Full.Unique
