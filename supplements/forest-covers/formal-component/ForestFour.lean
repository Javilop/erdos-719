module

public import ForestAttach

/-! At a four-position list choose a pair away from the single-use value and later attach the remaining pair as a leaf. -/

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

theorem batch_two (t u : Row β) (i : ι) :
    batch (fun _ => ({t,u} : Family β)) {i} = {(i,t),(i,u)} := by
  simp [batch]

omit [DecidableEq ι] in
theorem four_pairs (d : #(r₀ i₀) = 4) (m : i₀ ∈ X) (s : Spacious r₀ π X)
    (a : x₀ ∈ r₀ i₀) (h : Solitary r₀ π X i₀ x₀) :
    ∃ t u, Tiling (r₀ i₀) {u,t} ∧ x₀ ∈ u ∧ π x₀ ∉ t.image π ∧
      #(t.image π) = 2 ∧ #(u.image π) = 2 := by
  have b := s.one m
  rw [demand,ite_eq_left d] at b
  have c : 1 < #(((r₀ i₀).erase x₀).image π) := by
    have q : (r₀ i₀).image π ⊆ insert (π x₀) (((r₀ i₀).erase x₀).image π) := by
      rw [←image_insert,insert_erase a]
    have w := (card_le_card q).trans (card_insert_le _ _)
    omega
  obtain ⟨t,k,l,e⟩ := choose_pair c
  have v := k.trans (erase_subset _ _)
  let u := r₀ i₀ \ t
  have p : x₀ ∉ t := fun y => notMem_erase _ _ (k y)
  have f : x₀ ∈ u := mem_sdiff.mpr ⟨a,p⟩
  have r : #u = 2 := by unfold u; rw [card_sdiff_of_subset v,d,l]
  have z : u ≠ t := fun q => p (q ▸ f)
  have R : Disjoint u t := disjoint_left.mpr fun _ w => (mem_sdiff.mp w).2
  refine ⟨t,u,⟨?_,?_,?_⟩,f,?_,e,?_⟩
  · rw [card_pair_eq_two_iff.mpr z,demand,ite_eq_left d]
  · intro j y
    rw [mem_insert,mem_singleton] at y
    rcases y with rfl | rfl
    · exact ⟨sdiff_subset,r⟩
    exact ⟨v,l⟩
  · intro j y g w n
    rw [mem_insert,mem_singleton] at y w
    rcases y with rfl | rfl <;> rcases w with rfl | rfl
    · exact False.elim (n rfl)
    · exact R
    · exact R.symm
    exact False.elim (n rfl)
  · intro y
    obtain ⟨w,j,H⟩ := mem_image.mp y
    exact p ((h _ m _ (v j) H).2 ▸ j)
  obtain ⟨y,j,n⟩ := exists_mem_ne (by omega : 1 < #u) x₀
  have N : π y ≠ π x₀ := fun w => n (h _ m _ (mem_sdiff.mp j).1 w).2
  rw [near_two j f n r,image_insert,image_singleton,card_pair_eq_two_iff.mpr N]

theorem attach_four (m : i₀ ∈ X) (a : x₀ ∈ u₀) (h : Solitary r₀ π X i₀ x₀)
    (d : Tiling (r₀ i₀) {u₀,t₀}) (l : π x₀ ∉ t₀.image π)
    (e : #(t₀.image π) = 2) (k : #(u₀.image π) = 2)
    (b : Feasible r₀ (crush (t₀.image π) z ∘ π) (X.erase i₀)) :
    Feasible r₀ π X := by
  obtain ⟨f,c⟩ := b
  have g : Disjoint {i₀} (X.erase i₀) := by simp
  have w : ∀ i ∈ ({i₀} : Finset ι), Tiling (r₀ i) {u₀,t₀} := by simpa using d
  have p : Acyclic Prod.snd π (insert (i₀,t₀) (batch f (X.erase i₀))) :=
    lift_pair (r₀ := Prod.snd) (π := π) (i₀ := (i₀,t₀)) (z := z) (X := batch f (X.erase i₀))
      (show 1 < #(t₀.image π) by omega) c.2
  have q := select_join (f₀ := fun _ => {u₀,t₀}) (π := π) g w c.1 (by
    rw [batch_two,insert_union,singleton_union]
    apply p.leaf (show 1 < #(u₀.image π) by omega) a
    intro v
    rw [values,biUnion_insert,mem_union] at v
    rcases v with v | v
    · exact l v
    obtain ⟨j,r,y,s,q⟩ := mem_values.mp (batch_inside (π := π) c.1 v)
    exact (mem_erase.mp r).1 (h _ (mem_erase.mp r).2 _ s q).1)
  rwa [singleton_union,insert_erase m] at q

end Forests

end Representatives.Positions
