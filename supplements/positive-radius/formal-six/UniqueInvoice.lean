module

public import UniqueMarks
import all PrivateDirections

/-! Local obligations and the four classes of possible joint requests. Costs are measured in thirds of a face. -/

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


def Excused (Y : Scene 4 F M) (I : Piece α) (Q : Roster α) (t : Row α) :=
  Free Y I t ∨ Light Y I t ∧ 2 ≤ #(marks Y I t) ∧
    (#(marks Y I t) = 2 → label Y I t ∈ Q)

structure Invoice (Y : Scene 4 F M) (I : Piece α) (Q : Roster α) (A : Piece α) : Prop where
  faces : Faces 4 A
  test : ∀ t ∈ F, ¬Hits A t → Excused Y I Q t

def Price (Y : Scene 4 F M) (I : Piece α) (Q : Roster α) (m : ℕ) :=
  ∃ A, Invoice Y I Q A ∧ 3 * #A + m ≤ 5 * #I

theorem Invoice.mono (h : Invoice Y I s₁ A) (s : s₁ ⊆ s₂) : Invoice Y I s₂ A := by
  refine ⟨h.faces,fun t a n => ?_⟩
  rcases h.test _ a n with g | ⟨x,y,z⟩
  · exact .inl g
  exact .inr ⟨x,y,fun e => s (z e)⟩

theorem Price.mono {m : ℕ} (h : Price Y I s₁ m) (s : s₁ ⊆ s₂) :
    Price Y I s₂ m := by
  obtain ⟨A,i,b⟩ := h
  exact ⟨A,i.mono s,b⟩

inductive Pattern (α : Type*)
  | clear
  | hand (r H : Row α)
  | pivot (r : Row α) (a : α)
  | grid (r D : Row α)
  | ring (r d e : Row α)

def credit (n : ℕ) : Pattern α → ℕ
  | .clear => 0
  | .hand _ _ => 2
  | .pivot _ _ => 1
  | .grid _ _ => 2*n
  | .ring _ _ _ => 1

def SpecialTerms (Y : Scene 4 F M) (I : Piece α) (Q : Roster α) : Pattern α → Prop
  | .clear => Q = ∅
  | .hand r H => #H = 3 ∧ ∀ e ∈ Q, e.2 = r ∧ e.1 ⊆ H
  | .pivot r a => ∀ e ∈ Q, e.2 = r ∧ a ∈ e.1 ∧ Price Y I (Q.erase e) 1
  | .grid r D => #r = 2 ∧ #D = #I + 1 ∧ Disjoint r D ∧ 2 ≤ #I ∧
      ∀ e ∈ Q, e.1 = r ∧ e.2 ⊆ D
  | .ring r d e => Twin (r,d) ∧ Twin (r,e) ∧ Disjoint d e ∧
      Q = {(r,d),(r,e)} ∧ Price Y I {(r,d)} 1 ∧ Price Y I {(r,e)} 1

structure Deal (Y : Scene 4 F M) (I : Piece α) (Q : Roster α) (K : Pattern α) : Prop where
  base : Price Y I Q (credit #I K)
  shape : SpecialTerms Y I Q K

def HasDeal (Y : Scene 4 F M) (I : Piece α) := ∃ Q K, Deal Y I Q K

theorem clear_deal (a : Price Y I ∅ 0) : HasDeal Y I := ⟨_,.clear,a,rfl⟩

theorem hand_deal (r H : Row α) (a : Price Y I s₁ 2) (h : #H = 3)
    (j : ∀ e ∈ s₁, e.2 = r ∧ e.1 ⊆ H) : HasDeal Y I :=
  ⟨_,.hand r H,a,h,j⟩

theorem pivot_deal (r : Row α) (a : α) (x : Price Y I s₁ 1)
    (j : ∀ e ∈ s₁, e.2 = r ∧ a ∈ e.1 ∧ Price Y I (s₁.erase e) 1) :
    HasDeal Y I := ⟨_,.pivot r a,x,j⟩

theorem grid_deal (r H : Row α) (a : Price Y I s₁ (2 * #I))
    (p : #r = 2) (q : #H = #I + 1) (l : Disjoint r H) (n : 2 ≤ #I)
    (j : ∀ e ∈ s₁, e.1 = r ∧ e.2 ⊆ H) : HasDeal Y I :=
  ⟨_,.grid r H,a,p,q,l,n,j⟩

theorem ring_deal (x : Twin (r,p)) (y : Twin (r,q)) (z : Disjoint p q)
    (a : Price Y I {(r,p)} 1) (b : Price Y I {(r,q)} 1) : HasDeal Y I :=
  ⟨{(r,p),(r,q)},.ring r p q,a.mono (by simp),x,y,z,rfl,a,b⟩

variable [Nonempty α]

def Live (Y : Scene 4 F M) (Q : Piece α → Roster α) (I : Piece α) (e : Entry α) :=
  e ∈ Q I ∧ Real Y I e

def Linked (Y : Scene 4 F M) (Q : Piece α → Roster α) (I J : Piece α) (e : Entry α) :=
  I ≠ J ∧ Live Y Q I e ∧ Live Y Q J e.swap

def Clears (Y : Scene 4 F M) (B : Finset (Piece α)) (Q S : Piece α → Roster α)
    (A : Piece α) :=
  ∀ I ∈ B, ∀ J ∈ B, ∀ e, Linked Y Q I J e → e ∈ S I → e.swap ∈ S J →
    Hits A (e.1 ∪ e.2)

theorem market_cover (d : Division Y M B') (o : Best Y)
    {Q S : Piece α → Roster α} {A : Piece α → Piece α} {P : Piece α}
    (j : ∀ I ∈ B', Invoice Y I (S I) (A I))
    (s : ∀ I ∈ B', S I ⊆ Q I) (f : ∀ I ∈ B', A I ⊆ P)
    (g : Clears Y B' Q S P) (a : t ∈ F) : Hits P t := by
  by_contra ng
  have no (I) (i : I ∈ B') := (j _ i).test _ a (fun x => ng (hit_mono x (f I i)))
  obtain ⟨I,i,x⟩ := blocker d o a
  obtain ⟨l,m,r⟩ := (no I i).resolve_left x
  obtain ⟨J,y,n,z⟩ := second_blocker d o a i l m
  obtain ⟨_,l',r'⟩ := (no J y).resolve_left z
  obtain ⟨q,h,e⟩ := flip_label d o i y n (o.opt.family.size _ a) m l'
  have b : Live Y Q J (label Y I t).swap := by rw [e];exact ⟨s _ y (r' h),t,a,h,rfl⟩
  have w : Linked Y Q I J (label Y I t) := ⟨n,⟨s _ i (r q),t,a,q,rfl⟩,b⟩
  have k := g _ i _ y _ w (r q) (e.symm ▸ r' h)
  rw [label_row] at k
  exact ng k

end PrivateCover.Full.Unique
