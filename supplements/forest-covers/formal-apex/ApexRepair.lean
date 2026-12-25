module

public import ApexKonig

/-! Two prescribed sides of a matching. Start with an assignment on one side, then follow alternating chains from the missed targets on the other. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions.Forests.ApexProof
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F G D A B T J R Q M P E L U : Family α}
  {W X Y Z C H I K V S t u p q r s : Row α}
  {a b c d e f g h i j k l x y z v w a' b' c' x' y' : α} {m n : ℕ}

variable {σ τ : α → α}

inductive Needed (I C : Row α) (σ τ : α → α) : α → Prop where
  | start {x : α} : x ∈ C → x ∉ I.image σ → Needed I C σ τ x
  | step {x : α} : Needed I C σ τ x → σ (τ x) ∈ C → Needed I C σ τ (σ (τ x))

theorem Needed.mem (m : Needed I C σ τ x) : x ∈ C := by
  cases m with
  | start h _ => exact h
  | step _ h => exact h

def repair (I C : Row α) (σ τ : α → α) (x : α) : α :=
  if h : ∃ c, Needed I C σ τ c ∧ τ c = x then h.choose else σ x

theorem repair_cases (h : Set.InjOn σ ↑I) (a : ∀ c ∈ C, τ c ∈ I) (i : x ∈ I) :
    (Needed I C σ τ (repair I C σ τ x) ∧ τ (repair I C σ τ x) = x) ∨
    (repair I C σ τ x = σ x ∧ ¬Needed I C σ τ (σ x)) := by
  unfold repair
  split
  next b => exact .inl b.choose_spec
  next b =>
    refine .inr ⟨rfl,?_⟩
    intro m
    generalize e : σ x = z at m
    cases m with
    | start _ l => exact l (mem_image.mpr ⟨x,i,e⟩)
    | @step c l _ => exact b ⟨c,l,h (a c l.mem) i e.symm⟩

theorem repair_injective (h : Set.InjOn σ ↑I) (a : ∀ c ∈ C, τ c ∈ I) :
    Set.InjOn (repair I C σ τ) ↑I := by
  intro x i y j e
  rcases repair_cases h a i with ⟨m,l⟩ | ⟨m,l⟩ <;>
    rcases repair_cases h a j with ⟨n,k⟩ | ⟨n,k⟩
  · exact l.symm.trans ((congrArg τ e).trans k)
  · exact False.elim (k ((e.trans n) ▸ m))
  · exact False.elim (l ((e.symm.trans m) ▸ n))
  exact h i j (m.symm.trans (e.trans n))

theorem repair_contains (h : Set.InjOn σ ↑I) (b : Set.InjOn τ ↑C) (a : ∀ c ∈ C, τ c ∈ I) :
    C ⊆ I.image (repair I C σ τ) := by
  intro x i
  by_cases k : Needed I C σ τ x
  · refine mem_image.mpr ⟨τ x,a x i,?_⟩
    unfold repair
    have q : ∃ c, Needed I C σ τ c ∧ τ c = τ x := ⟨x,k,rfl⟩
    rw [dite_eq_left q]
    exact b q.choose_spec.1.mem i q.choose_spec.2
  have g : x ∈ I.image σ := by_contra (fun n => k (.start i n))
  obtain ⟨y,j,rfl⟩ := mem_image.mp g
  refine mem_image.mpr ⟨_,j,?_⟩
  rcases repair_cases h a j with ⟨l,e⟩ | ⟨l,_⟩
  · exact False.elim (k (e ▸ l.step (e.symm ▸ i)))
  exact l

theorem repair_allowed {R : α → α → Prop}
    (h : Set.InjOn σ ↑I) (a : ∀ c ∈ C, τ c ∈ I)
    (p : ∀ x ∈ I, R x (σ x)) (q : ∀ y ∈ C, R (τ y) y) :
    ∀ x ∈ I, R x (repair I C σ τ x) := by
  intro x i
  rcases repair_cases h a i with ⟨m,n⟩ | ⟨m,_⟩
  · have z := q _ m.mem
    rw [n] at z
    exact z
  rw [m]
  exact p x i

end Representatives.Positions.Forests.ApexProof
