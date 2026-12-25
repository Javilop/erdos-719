module

public import UniqueThird
import all PrivateDirections

/-! The receiving event at one pair has probability at most one half, and receiving from two mutually disjoint pairs has probability at most a third. -/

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


theorem Earlier.relabel :
    Earlier (φ ∘ σ) C R ↔ Earlier φ (C.image σ) (R.image σ) := by
  constructor
  · rintro ⟨a,i,j⟩
    refine ⟨_,mem_image_of_mem _ i,?_⟩
    intro b m
    obtain ⟨c,l,rfl⟩ := mem_image.mp m
    exact j _ l
  rintro ⟨a,i,j⟩
  obtain ⟨x,l,rfl⟩ := mem_image.mp i
  exact ⟨x,l,fun y m => j _ (mem_image_of_mem _ m)⟩

theorem swap_pairs (i : C ⊆ U) (j : R ⊆ U) (n : Twin (C,R)) :
    ∃ σ, Stable U σ ∧ C.image σ = R ∧ R.image σ = C ∧
      ∀ E, Disjoint E C → Disjoint E R → E.image σ = E := by
  obtain ⟨l,m,d⟩ := n
  change #C = 2 at l
  change #R = 2 at m
  change Disjoint C R at d
  obtain ⟨a,b,x,rfl⟩ := card_eq_two.mp l
  obtain ⟨c,f,y,rfl⟩ := card_eq_two.mp m
  have a' : a ∈ U := i (by simp)
  have b' : b ∈ U := i (by simp)
  have c' : c ∈ U := j (by simp)
  have f' : f ∈ U := j (by simp)
  have g : b ≠ c := fun p => disjoint_left.mp d (show b ∈ ({a,b} : Row α) by simp)
    (by rw [p];simp)
  have h : f ≠ a := fun p => disjoint_left.mp d (show f ∈ ({a,b} : Row α) by rw [p];simp)
    (by simp)
  let σ := (Equiv.swap a c).trans (Equiv.swap b f)
  refine ⟨σ,fun z => (stable_swap a' c' z).trans (stable_swap b' f' _),?_,?_,?_⟩
  · simp [σ,Equiv.swap_apply_of_ne_of_ne g.symm y,Equiv.swap_apply_of_ne_of_ne x.symm g]
  · simp [σ,Equiv.swap_apply_of_ne_of_ne x h.symm,Equiv.swap_apply_of_ne_of_ne h y.symm]
  intro E p q
  refine Eq.trans (image_congr (g := id) ?_) image_id
  intro z k
  have r := disjoint_left.mp p k
  have s := disjoint_left.mp q k
  simp only [mem_insert,mem_singleton,not_or] at r s
  exact congrArg (Equiv.swap b f) (Equiv.swap_apply_of_ne_of_ne r.1 s.1) |>.trans
    (Equiv.swap_apply_of_ne_of_ne r.2 s.2)

theorem Orders.half (o : Orders U Ω) (i : C ⊆ U) (j : R ⊆ U) (n : Twin (C,R)) :
    2 * ∑ φ ∈ Ω, occurs (Earlier φ C R) ≤ #Ω := by
  obtain ⟨σ,h,x,y,_⟩ := swap_pairs i j n
  have d := o.relabel h (fun φ => occurs (Earlier φ C R))
  simp only [Earlier.relabel,x,y] at d
  have e : ∑ φ ∈ Ω, (occurs (Earlier φ C R) + occurs (Earlier φ R C)) ≤ ∑ _φ ∈ Ω, 1 := by
    refine sum_le_sum ?_
    intro φ _
    by_cases q : Earlier φ C R
    · simp [occurs,q,q.asymm]
    simp [occurs,q]
    split <;> decide
  rw [sum_add_distrib,←d] at e
  simp at e
  omega

theorem Orders.last (o : Orders U Ω) (i : C ⊆ U) (j : R ⊆ U) (k : E ⊆ U)
    (n : Twin (C,R)) (m : Twin (E,R)) (s : Disjoint C E) :
    3 * ∑ φ ∈ Ω, occurs (Earlier φ C R ∧ Earlier φ E R) ≤ #Ω := by
  obtain ⟨σ,h,x,y,z⟩ := swap_pairs i j n
  obtain ⟨τ,l,t,u,v⟩ := swap_pairs k j m
  have d := o.relabel h (fun φ => occurs (Earlier φ C R ∧ Earlier φ E R))
  have p := o.relabel l (fun φ => occurs (Earlier φ C R ∧ Earlier φ E R))
  simp only [Earlier.relabel,x,y,z E s.symm m.sep] at d
  simp only [Earlier.relabel,t,u,v C s n.sep] at p
  have e : ∑ φ ∈ Ω, (occurs (Earlier φ C R ∧ Earlier φ E R) +
      occurs (Earlier φ R C ∧ Earlier φ E C) + occurs (Earlier φ C E ∧ Earlier φ R E))
      ≤ ∑ _φ ∈ Ω, 1 := by
    refine sum_le_sum ?_
    intro φ _
    by_cases q : Earlier φ C R ∧ Earlier φ E R
    · simp [occurs,q.1,q.2,q.1.asymm,q.2.asymm]
    by_cases g : Earlier φ R C ∧ Earlier φ E C
    · simp [occurs,q,g.1,g.2,g.2.asymm]
    simp only [occurs,ite_eq_right q,ite_eq_right g]
    split <;> decide
  rw [sum_add_distrib,sum_add_distrib,←d,←p] at e
  simp at e
  omega

end PrivateCover.Full.Unique
