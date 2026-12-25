module

public import ComponentSupport

/-! A row touching the packing can touch rows in only one pair component. Any local increase therefore gives an increase of the same size globally. -/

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

def vicinity (F B : Family α) := F.filter fun t => ∃ u ∈ B, Touch t u

theorem mem_vicinity : t ∈ vicinity F B ↔ t ∈ F ∧ ∃ u ∈ B, Touch t u := mem_filter

theorem vicinity_sub (F B : Family α) : vicinity F B ⊆ F := filter_subset _ _

theorem vicinity_extends (o : ∀ t ∈ F, #t = 4) (m : B ⊆ F) : B ⊆ vicinity F B :=
  fun t h => mem_vicinity.mpr ⟨m h,t,h,by rw [Touch,inter_self,o _ (m h)];decide⟩

theorem vicinity_union (F : Family α) (m : B ⊆ A) :
    vicinity F B ∪ vicinity F (A \ B) = vicinity F A := by
  ext t
  simp only [mem_union,mem_vicinity]
  constructor
  · rintro (⟨a,u,b,c⟩ | ⟨a,u,b,c⟩)
    · exact ⟨a,u,m b,c⟩
    exact ⟨a,u,(mem_sdiff.mp b).1,c⟩
  rintro ⟨a,u,b,c⟩
  by_cases q : u ∈ B
  · exact .inl ⟨a,u,q,c⟩
  exact .inr ⟨a,u,mem_sdiff.mpr ⟨b,q⟩,c⟩

theorem ClosedRows.avoids (a : ClosedRows A B) (o : ∀ t ∈ F, #t = 4)
    (l : Packing A) (b : B ⊆ A) (m : v ∈ vicinity F B) (k : u ∈ A \ B) :
    Avoid v u := by
  obtain ⟨i,t,j,h⟩ := mem_vicinity.mp m
  obtain ⟨c,d⟩ := mem_sdiff.mp k
  have n : t ≠ u := fun e => d (e ▸ j)
  exact not_touch.mp fun q => d (a _ j _ c (touch_pair o l (b j) c n i h q))

theorem ClosedRows.lift (a : ClosedRows A B) (o : ∀ t ∈ F, #t = 4)
    (m : A ⊆ F) (l : Packing A) (b : B ⊆ A) (k : C ⊆ vicinity F B)
    (r : Packing C) (h : #C = #B + 1) : FullOutcome F #A := by
  obtain ⟨d,e,f⟩ := append_rows (B := A \ B) o (k.trans (vicinity_sub _ _)) r id
    (fun _ x => m (mem_sdiff.mp x).1)
    (fun _ x _ y => l _ (mem_sdiff.mp x).1 _ (mem_sdiff.mp y).1)
    (fun _ x _ y => a.avoids o l b (k y) x)
  have := card_sdiff_add_card_eq_card b
  exact .inl ⟨_,d,e,by omega⟩

theorem outside_gain (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (a : t ∈ F) (h : t ∉ vicinity F A) : FullOutcome F #A := by
  have v : ∀ u ∈ A, Avoid t u :=
    fun u b => not_touch.mp fun q => h (mem_vicinity.mpr ⟨a,u,b,q⟩)
  obtain ⟨d,e,f⟩ := append_rows (B := A) o (singleton_subset_iff.mpr a)
    (show Packing {t} by simp [Packing]) id m l (fun u x y i => (mem_singleton.mp i).symm ▸ v _ x)
  rw [card_singleton,Nat.add_comm] at f
  exact .inl ⟨_,d,e,f⟩

end Representatives.Positions
