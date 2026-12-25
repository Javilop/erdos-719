module

public import UniqueScore
import all PrivateDirections

/-! Simultaneous choices by strong induction on the sum of walk lengths. Stepping back only on the representative side proves the required asymmetric comparison. -/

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

variable {Y : Scene 4 F M} {S : Piece α → Roster α}


theorem rollback {n : ℕ} (a : Walk Y I n s₁) :
    s₁ = initial Y I ∨ ∃ m s, n = m + 1 ∧ Walk Y I m s ∧ Next s s₁ := by
  cases a with
  | start => exact .inl rfl
  | step g i _ => exact .inr ⟨_,_,rfl,g,i⟩

theorem smaller {β : Type*} [DecidableEq β] (t : β → ℕ) {n : ℕ} {a : β} {B : Finset β}
    (i : a ∈ B) (e : t a = n + 1) :
    ∑ b ∈ B, Function.update t a n b < ∑ b ∈ B, t b := by
  let l := Function.update t a n
  have j : ∑ b ∈ B.erase a, l b = ∑ b ∈ B.erase a, t b :=
    sum_congr rfl fun _ s => Function.update_of_ne (mem_erase.mp s).1 _ _
  rw [←sum_erase_add _ l i,←sum_erase_add _ t i,j,e]
  simp [l]

variable [Nonempty α]

theorem parallel (d : Division Y M B') (o : Best Y) (height : ℕ)
    (t : Piece α → ℕ) (g : ∀ C ∈ B', Walk Y C (t C) (S C))
    (size : ∑ C ∈ B', t C = height) : Compatible B' S := by
  induction height using Nat.strong_induction_on generalizing t S with
  | ind height ih =>
    have h : Admissible Y B' S := fun _ c => (g _ c).state o.opt (d.inside _ c)
    refine Consistent.full d o ?_ h
    intro I i J j n p l e a
    rcases rollback (g _ j) with z | ⟨m,r,b,w,y⟩
    · rw [z] at a
      have u := (mem_initial.mp a).1
      exact ((h _ i).in_scope p l).avoid (d.inside _ j u)
        (fun v => disjoint_left.mp (d.separate _ i _ j n) v u)
    let t' := Function.update t J m
    let S' := Function.update S J r
    have gs : ∀ C ∈ B', Walk Y C (t' C) (S' C) := by
      intro C c
      by_cases eq : C = J
      · subst C;simpa [S',t'] using w
      simpa only [S',t',Function.update_of_ne eq] using g C c
    have hs : ∑ C ∈ B', t' C < height := by rw [←size];exact smaller t j b
    have f := ih _ hs t' gs rfl
    exact f _ i _ j n p (by simpa only [S',Function.update_of_ne n] using l)
      e.1 (by simpa [S'] using y _ a)

theorem simultaneous (d : Division Y M B') (o : Best Y)
    (g : ∀ C ∈ B', Available Y C (S C)) : Compatible B' S := by
  have s (C : Piece α) : ∃ n, C ∈ B' → Walk Y C n (S C) := by
    by_cases c : C ∈ B'
    · obtain ⟨n,y⟩ := g _ c
      exact ⟨n,fun _ => y⟩
    exact ⟨0,fun j => False.elim (c j)⟩
  choose t f using s
  exact parallel d o _ t f rfl

theorem assembled (d : Division Y M B') (o : Best Y)
    (g : ∀ C ∈ B', Available Y C (S C)) :
    Valid F (B'.biUnion S) ∧ Opt F (rows (B'.biUnion S)) := by
  have h : Admissible Y B' S := fun _ c => (g _ c).state o.opt (d.inside _ c)
  have f := (simultaneous d o g).consistent
  have v := f.valid (fun _ i => (h _ i).valid)
  exact ⟨v,o.opt.of_size v (f.count d h)⟩

theorem pairwise_choices (d : Division Y M B') (o : Best Y) (i : I ∈ B') (j : J ∈ B')
    (n : I ≠ J) (x : Available Y I s₁) (y : Available Y J s₂)
    (a : Uses s₁ p) (b : Uses s₂ q) : Avoid 4 p q := by
  let S := fun C => if C = I then s₁ else if C = J then s₂ else initial Y C
  have g : ∀ C ∈ B', Available Y C (S C) := by
    intro C _
    unfold S
    split
    next e => exact e.symm ▸ x
    split
    next e => exact e.symm ▸ y
    exact walk_init _ _
  exact simultaneous d o g _ i _ j n p (by simpa [S] using a) q
    (by simpa [S,n.symm] using b)

end PrivateCover.Full.Unique
