module

public import UniqueCommon
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
import all PrivateDirections

/-! Uniform common orders as a finite sample. No finiteness assumption on the ambient vertex type is needed. -/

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

variable {U C E L : Row α} {Ω : Finset (α → ℕ)} {φ : α → ℕ} {σ : Equiv.Perm α}


def Stable (U : Row α) (σ : Equiv.Perm α) := ∀ a, a ∈ U ↔ σ a ∈ U

structure Orders (U : Row α) (Ω : Finset (α → ℕ)) : Prop where
  live : Ω.Nonempty
  strict : ∀ φ ∈ Ω, Set.InjOn φ U
  closed : ∀ σ, Stable U σ → ∀ φ ∈ Ω, φ ∘ σ ∈ Ω

def orderOf (U : Row α) (π : Equiv.Perm U) (x : α) : ℕ :=
  if i : x ∈ U then ((Fintype.equivFin U) (π ⟨x,i⟩)).val else 0

theorem orders_exist (U : Row α) : ∃ Ω, Orders U Ω := by
  refine ⟨univ.image (orderOf U),⟨_,mem_image_of_mem _ (mem_univ (Equiv.refl U))⟩,?_,?_⟩
  · intro φ h
    obtain ⟨π,_,rfl⟩ := mem_image.mp h
    intro x i y j e
    change x ∈ U at i
    change y ∈ U at j
    rw [orderOf,dite_eq_left i,orderOf,dite_eq_left j] at e
    exact congrArg Subtype.val (π.injective ((Fintype.equivFin U).injective (Fin.ext e)))
  intro σ e φ h
  obtain ⟨π,_,rfl⟩ := mem_image.mp h
  let q : Equiv.Perm U := σ.subtypeEquiv (fun a => e a)
  refine mem_image.mpr ⟨q.trans π,mem_univ _,?_⟩
  funext x
  by_cases i : x ∈ U
  · simp only [Function.comp_apply,orderOf,dite_eq_left i,dite_eq_left ((e x).mp i)]
    rfl
  simp only [Function.comp_apply,orderOf,dite_eq_right i,dite_eq_right (mt (e x).mpr i)]

omit [DecidableEq α] in
theorem Orders.relabel (o : Orders U Ω) (h : Stable U σ) (f : (α → ℕ) → ℕ) :
    ∑ φ ∈ Ω, f φ = ∑ φ ∈ Ω, f (φ ∘ σ) := by
  have g : Stable U σ.symm := by
    intro x
    simpa only [Equiv.apply_symm_apply] using (h (σ.symm x)).symm
  symm
  apply sum_bij' (fun φ _ => φ ∘ σ) (fun φ _ => φ ∘ σ.symm)
  · exact o.closed _ h
  · exact o.closed _ g
  · intro φ _
    funext x
    simp
  · intro φ _
    funext x
    simp
  exact fun _ _ => rfl

theorem stable_swap (i : a ∈ U) (j : b ∈ U) : Stable U (Equiv.swap a b) := by
  intro x
  by_cases n : x = a
  · subst x
    simp [i,j]
  by_cases m : x = b
  · subst x
    simp [i,j]
  rw [Equiv.swap_apply_of_ne_of_ne n m]

def occurs (P : Prop) : ℕ := if P then 1 else 0

def First (φ : α → ℕ) (a : α) (R : Row α) := ∀ b ∈ R, φ a < φ b

def Earlier (φ : α → ℕ) (C R : Row α) := ∃ a ∈ C, First φ a R

omit [DecidableEq α] in
theorem Earlier.asymm (h : Earlier φ C R) : ¬Earlier φ R C := by
  rintro ⟨b,i,j⟩
  obtain ⟨a,l,d⟩ := h
  exact lt_asymm (d b i) (j a l)

omit [DecidableEq α] in
theorem Orders.assign (o : Orders U Ω) (f : φ ∈ Ω) (i : C ⊆ U) (j : R ⊆ U)
    (n : Twin (C,R)) : Earlier φ C R ∨ Earlier φ R C := by
  obtain ⟨a,l,z⟩ := exists_min_image C φ (card_pos.mp (n.left.symm ▸ (by decide : 0 < 2)))
  obtain ⟨b,m,w⟩ := exists_min_image R φ (card_pos.mp (n.right.symm ▸ (by decide : 0 < 2)))
  have d : φ a ≠ φ b := fun e => disjoint_left.mp n.sep l
    ((o.strict _ f (i l) (j m) e).symm ▸ m)
  rcases lt_or_gt_of_ne d with x | x
  · exact .inl ⟨a,l,fun c h => x.trans_le (w c h)⟩
  exact .inr ⟨b,m,fun c h => x.trans_le (z c h)⟩

end PrivateCover.Full.Unique
