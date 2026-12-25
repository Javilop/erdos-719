module

public import ForestSelection

/-! Passing from indexed selections to ordinary edges, lifting the contracted forest and checking distinctness of all projected choices. -/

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

namespace Forests

variable {ι β γ : Type*} [DecidableEq ι] [DecidableEq β] [DecidableEq γ]
  {X Y Z : Finset ι} {r₀ : ι → Row β} {π : β → α} {ρ : α → γ} {i₀ j₀ : ι}
  {f₀ : ι → Family β} {s₀ t₀ u₀ v₀ : Row β} {x₀ y₀ z₀ w₀ : β}

omit [DecidableEq ι] in
theorem Acyclic.erase_tags (d : Acyclic r₀ π X) :
    Acyclic id π (X.image r₀) := by
  intro T a l
  let Y := X.filter fun i => r₀ i ∈ T
  have b : T ⊆ Y.image r₀ := by
    intro t h
    obtain ⟨i,m,rfl⟩ := mem_image.mp (a h)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨m,h⟩,rfl⟩
  have c := (card_le_card b).trans card_image_le
  have k := card_pos.mp ((card_pos.mpr l).trans_le c)
  refine c.trans_lt ((d _ (filter_subset _ _) k).trans_le (card_le_card ?_))
  intro x m
  obtain ⟨i,j,y,v,rfl⟩ := mem_values.mp m
  exact at_values (mem_filter.mp j).2 v

omit [DecidableEq ι] [DecidableEq β] in
theorem Acyclic.forest (d : Acyclic r₀ π X) (k : ∀ i ∈ X, #(r₀ i) = 2) :
    Forest (X.image fun i => (r₀ i).image π) := by
  have b : Acyclic (fun i => (r₀ i).image π) id X := by
    intro Y a l
    have e : values (fun i => (r₀ i).image π) id Y = values r₀ π Y := by
      simp only [values,image_id]
    rw [e]
    exact d Y a l
  refine ⟨?_,b.erase_tags⟩
  intro t m
  obtain ⟨i,a,rfl⟩ := mem_image.mp m
  have p := d.one a
  exact le_antisymm (card_image_le.trans (k i a).le) p

omit [DecidableEq β] in
theorem Acyclic.inject (d : Acyclic r₀ π X) (k : ∀ i ∈ X, #(r₀ i) = 2) :
    Set.InjOn (fun i => (r₀ i).image π) ↑X := by
  intro i m j l e
  by_contra ng
  have h := d _ (insert_subset m (singleton_subset_iff.mpr l)) (insert_nonempty _ _)
  change (r₀ i).image π = (r₀ j).image π at e
  rw [card_pair_eq_two_iff.mpr ng,values,biUnion_insert,singleton_biUnion,e,union_idempotent] at h
  exact Nat.not_lt_of_ge (card_image_le.trans (k j l).le) h

def raw (G : ι → Family β) (X : Finset ι) := (batch G X).image Prod.snd

theorem mem_raw : t₀ ∈ raw f₀ X ↔ ∃ i ∈ X, t₀ ∈ f₀ i := by
  constructor
  · intro l
    obtain ⟨a,m,rfl⟩ := mem_image.mp l
    exact ⟨_,mem_batch.mp m⟩
  rintro ⟨i,m,h⟩
  exact mem_image.mpr ⟨(i,t₀),batch_add m h,rfl⟩

theorem Select.edges (h : Select r₀ π X f₀) : ∀ t ∈ raw f₀ X, #t = 2 := by
  intro t m
  obtain ⟨i,k,q⟩ := mem_raw.mp m
  exact ((h.1 _ k).2.1 _ q).2

theorem Select.lift (h : Select r₀ π X f₀) {D : Family β} (p : Forest D)
    (b : Collapsed id id π D) : Forest (D ∪ raw f₀ X) := by
  refine ⟨?_,p.2.lift b h.2.erase_tags⟩
  intro t l
  exact (mem_union.mp l).elim (p.1 _) (h.edges _)

theorem Select.to_forest (h : Select r₀ (@id β) X f₀) : Forest (raw f₀ X) :=
  ⟨h.edges,h.2.erase_tags⟩

end Forests

end Representatives.Positions
