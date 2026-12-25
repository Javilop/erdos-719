module

public import UniqueRing
import all PrivateDirections

/-! For a grid, buying a point means taking its union with the common pair. At a hand we leave one late point unbought, and at a pivot we need only the pivot itself. -/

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

variable [Nonempty α] {Y : Scene 4 F M} {C E L U : Row α}
  {Ω : Finset (α → ℕ)} {φ : α → ℕ} {K : Pattern α} {N : Piece α}

variable {Z : Market Y}


def trim (C : Row α) := C.erase (pick C)

theorem trim_sub (C : Row α) : trim C ⊆ C := erase_subset _ _

theorem trim_cover (s : E ⊆ C) (m : #E = 2) : ∃ a ∈ E, a ∈ trim C := by
  obtain ⟨x,y,n,f⟩ := card_eq_two.mp m
  rw [f] at s ⊢
  by_cases q : x = pick C
  · have j : y ∈ ({x,y} : Row α) := by simp
    exact ⟨y,j,mem_erase.mpr ⟨fun w => n (q.trans w.symm),s j⟩⟩
  exact ⟨x,mem_insert_self _ _,mem_erase.mpr ⟨q,s (mem_insert_self _ _)⟩⟩

theorem trim_bound (s : #C ≤ 3) : 3 * #(trim C) ≤ 2 * #C := by
  by_cases i : C.Nonempty
  · have f := card_erase_add_one (pick_mem i)
    unfold trim
    omega
  rw [not_nonempty_iff_eq_empty.mp i]
  simp [trim]

omit [Nonempty α] in
theorem by_point (s : C ⊆ E) (m : #R = 2) (d : Disjoint R E) :
    ∃ B, Faces 4 B ∧ #B ≤ #C ∧ ∀ z, (∃ x ∈ z, x ∈ C) → Hits B (R ∪ z) := by
  let P := fun a => insert a R
  refine ⟨C.image P,?_,card_image_le,?_⟩
  · intro p i
    obtain ⟨a,j,rfl⟩ := mem_image.mp i
    dsimp only [P]
    rw [card_insert_of_notMem (disjoint_left.mp d.symm (s j)),m]
  rintro z ⟨a,i,j⟩
  exact ⟨P a,mem_image_of_mem _ j,insert_subset (mem_union_right _ i) subset_union_left⟩

def late (R C : Row α) (φ : α → ℕ) := C.filter fun x => ¬First φ x R

def supplement (R C : Row α) (φ : α → ℕ) : Pattern α → Row α
  | .hand _ H => trim (late R (C ∩ H) φ)
  | .pivot _ a => late R (C ∩ {a}) φ
  | _ => ∅

theorem supplement_sub (R C : Row α) (φ : α → ℕ) (K : Pattern α) :
    supplement R C φ K ⊆ C := by
  cases K with
  | hand r H => exact Subset.trans (trim_sub _) (Subset.trans (filter_subset _ _) inter_subset_left)
  | pivot r a => exact Subset.trans (filter_subset _ _) inter_subset_left
  | _ => exact empty_subset _

theorem supplement_hit (k : Deal Y I s₁ K) (h : UClass K)
    (x : e₁ ∈ s₁) (m : #e₁.1 = 2) (d : e₁.1 ⊆ C) (l : ¬Earlier φ e₁.1 R) :
    ∃ a ∈ e₁.1, a ∈ supplement R C φ K := by
  have g := k.shape
  cases K with
  | hand r H =>
    apply trim_cover _ m
    intro a i
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨d i,(g.2 e₁ x).2 i⟩,fun p => l ⟨a,i,p⟩⟩
  | pivot r a =>
    have i := (g e₁ x).2.1
    exact ⟨a,i,mem_filter.mpr ⟨mem_inter.mpr ⟨d i,mem_singleton_self _⟩,fun p => l ⟨a,i,p⟩⟩⟩
  | _ => exact False.elim h

end PrivateCover.Full.Unique
