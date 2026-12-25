module

public import UniqueBest
import all PrivateDirections

/-! A local walk may change labels. Its next representatives must come from earlier representatives or their private rows. -/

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

variable {B' : Finset (Piece α)} {s₁ s₂ s₃ : Roster α} {e₁ e₂ e₃ : Entry α}

variable {Y : Scene 4 F M} {n₁ n₂ : ℕ}


def Uses (s : Roster α) (p : Row α) :=
  ∃ e ∈ s, p = e.1 ∨ p = e.2

def Next (s r : Roster α) := ∀ e ∈ r, Uses s e.1

structure LocalState (Y : Scene 4 F M) (I : Piece α) (s : Roster α) : Prop where
  valid : Valid F s
  count : #s = #I
  in_scope : ∀ p, Uses s p → Scope 4 F M I p
  lower : score (initial Y I) ≤ score s

inductive Walk (Y : Scene 4 F M) (I : Piece α) : ℕ → Roster α → Prop
  | start : Walk Y I 0 (initial Y I)
  | step {n : ℕ} {s r : Roster α} (before : Walk Y I n s)
      (move : Next s r) (after : LocalState Y I r) (small : #(I \ rows r) ≤ 3) : Walk Y I (n+1) r

def Available (Y : Scene 4 F M) (I : Piece α) (s : Roster α) := ∃ n, Walk Y I n s

theorem walk_init (Y : Scene 4 F M) (I : Piece α) : Available Y I (initial Y I) :=
  ⟨0,.start⟩

theorem initial_state (o : Opt F M) (Y : Scene 4 F M) (a : I ⊆ M) :
    LocalState Y I (initial Y I) := by
  refine ⟨initial_valid o Y a,initial_count _ _,?_,le_rfl⟩
  rintro p ⟨e,i,j⟩
  obtain ⟨u,h,rfl⟩ := mem_image.mp i
  rcases j with rfl | rfl
  · exact Y.frame.in_scope (a h) h
  exact private_scope (Y.good _ (o.singles_eq.symm ▸ a h)).1 h

theorem Walk.state (g : Walk Y I n₁ s₁) (o : Opt F M) (a : I ⊆ M) :
    LocalState Y I s₁ := by
  cases g with
  | start => exact initial_state o Y a
  | step _ _ h _ => exact h

theorem Available.state (g : Available Y I s₁) (o : Opt F M) (a : I ⊆ M) :
    LocalState Y I s₁ :=
  g.choose_spec.state o a

theorem Walk.close (g : Walk Y I n₁ s₁) : #(I \ rows s₁) ≤ 3 := by
  cases g with
  | start => simp [initial_rows]
  | step _ _ _ l => exact l

theorem Available.close (g : Available Y I s₁) : #(I \ rows s₁) ≤ 3 :=
  g.choose_spec.close

theorem Available.extend (g : Available Y I s₁) (m : Next s₁ s₂) (h : LocalState Y I s₂)
    (l : #(I \ rows s₂) ≤ 3) : Available Y I s₂ := ⟨_,.step g.choose_spec m h l⟩

variable {S : Piece α → Roster α}

def Admissible (Y : Scene 4 F M) (B : Finset (Piece α)) (S : Piece α → Roster α) :=
  ∀ C ∈ B, LocalState Y C (S C)

def Consistent (B : Finset (Piece α)) (S : Piece α → Roster α) :=
  ∀ C ∈ B, ∀ D ∈ B, C ≠ D → ∀ p, Uses (S C) p → ∀ e ∈ S D, Avoid 4 p e.1

def Compatible (B : Finset (Piece α)) (S : Piece α → Roster α) :=
  ∀ C ∈ B, ∀ D ∈ B, C ≠ D → ∀ p, Uses (S C) p → ∀ q, Uses (S D) q → Avoid 4 p q

omit [DecidableEq α] in
theorem Uses.first (g : e₁ ∈ s₁) : Uses s₁ e₁.1 := ⟨_,g,.inl rfl⟩

omit [DecidableEq α] in
theorem Uses.second (g : e₁ ∈ s₁) : Uses s₁ e₁.2 := ⟨_,g,.inr rfl⟩

theorem Compatible.consistent (h : Compatible B' S) : Consistent B' S :=
  fun _ i _ j n _ s _ a => h _ i _ j n _ s _ (Uses.first a)

theorem Consistent.valid (k : Consistent B' S) (h : ∀ C ∈ B', Valid F (S C)) :
    Valid F (B'.biUnion S) := by
  constructor
  · intro e i
    obtain ⟨C,c,e'⟩ := mem_biUnion.mp i
    exact (h _ c).good _ e'
  · intro e i f j n
    obtain ⟨C,c,e'⟩ := mem_biUnion.mp i
    obtain ⟨D,d,f'⟩ := mem_biUnion.mp j
    by_cases q : C = D
    · subst D;exact (h _ c).apart _ e' _ f' n
    exact k _ c _ d q _ (Uses.first e') _ f'
  intro e i f j n
  obtain ⟨C,c,e'⟩ := mem_biUnion.mp i
  obtain ⟨D,d,f'⟩ := mem_biUnion.mp j
  by_cases q : C = D
  · subst D;exact (h _ c).alone _ e' _ f' n
  exact k _ c _ d q _ (Uses.second e') _ f'

end PrivateCover.Full.Unique
