module

public import PositionDouble

/-! A finite two-clause formulation. Use the same option twice at forced rows. A conflict forbids the conjunction of the two indicated Boolean values. -/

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

variable {assign : Row α → Part α}

abbrev Choice (α : Type*) := Row α → Bool → Part α
abbrev Literal (α : Type*) := Row α × Bool

variable {c₀ : Choice α}

def Lists (F : Family α) (S P : Parts α) (c : Choice α) :=
  ∀ t, Pending F S P t → contacts S t = {c t false,c t true}

def literals (F : Family α) := F ×ˢ ({false,true} : Finset Bool)

def clauses (F : Family α) (S P : Parts α) (c : Choice α) :=
  ((literals F) ×ˢ (literals F)).filter fun z =>
    Pending F S P z.1.1 ∧ Pending F S P z.2.1 ∧
    c z.1.1 z.1.2 = c z.2.1 z.2.2 ∧ ¬Compatible P z.1.1 z.2.1

def Solves (F : Family α) (S P : Parts α) (c : Choice α) (b : Row α → Bool) :=
  ∀ z ∈ clauses F S P c, b z.1.1 ≠ z.1.2 ∨ b z.2.1 ≠ z.2.2

theorem lists_exist (o : Product F S P) (s : Stable F S P) :
    ∃ c, Lists F S P c := by
  have v : ∀ t, ∃ f : Bool → Part α,
      Pending F S P t → contacts S t = {f false,f true} := by
    intro t
    by_cases h : Pending F S P t
    swap
    · exact ⟨fun _ => (∅,∅),fun p => False.elim (h p)⟩
    rcases h.either o s with m | ⟨i,_,m⟩
    · obtain ⟨i,j,_,e⟩ := card_eq_two.mp (mem_both.mp m).2
      exact ⟨fun b => if b then j else i,fun _ => e⟩
    exact ⟨fun _ => i,fun _ => by rw [(mem_lone.mp m).2];simp⟩
  choose c d using v
  exact ⟨c,d⟩

theorem clause_count (F : Family α) (S P : Parts α) (c : Choice α) :
    #(clauses F S P c) ≤ (#F * 2) * (#F * 2) := by
  apply (card_filter_le _ _).trans
  rw [card_product,literals,card_product]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ card_le_two) (Nat.mul_le_mul_left _ card_le_two)

theorem assignment_of_bits (h : Lists F S P c₀) {b : Row α → Bool} (k : Solves F S P c₀ b) :
    Assignment F S P ∅ (fun t => c₀ t (b t)) := by
  constructor
  · intro t m _
    apply mem_contacts.mp
    rw [h _ m]
    cases b t <;> simp
  intro t u m _ l _ d
  by_contra ng
  have i : (t,b t) ∈ literals F := mem_product.mpr ⟨m.1,by cases b t <;> simp⟩
  have j : (u,b u) ∈ literals F := mem_product.mpr ⟨l.1,by cases b u <;> simp⟩
  have y := k ((t,b t),(u,b u)) (mem_filter.mpr ⟨mem_product.mpr ⟨i,j⟩,m,l,d,ng⟩)
  exact y.elim (fun v => v rfl) (fun v => v rfl)

theorem bits_of_assignment (h : Lists F S P c₀) (m : Assignment F S P ∅ assign) :
    ∃ b, Solves F S P c₀ b := by
  let b := fun t => decide (assign t ≠ c₀ t false)
  have e : ∀ t, Pending F S P t → assign t = c₀ t (b t) := by
    intro t i
    have d := mem_contacts.mpr (m.owner t i (notMem_empty _))
    rw [h _ i,mem_insert,mem_singleton] at d
    unfold b
    by_cases q : assign t = c₀ t false
    · simp [q]
    rw [decide_eq_true q]
    exact d.resolve_left q
  refine ⟨b,?_⟩
  rintro ⟨⟨t,a⟩,⟨u,v⟩⟩ k
  obtain ⟨_,i,j,l,d⟩ := mem_filter.mp k
  change b t ≠ a ∨ b u ≠ v
  by_contra ng
  push Not at ng
  apply d
  refine m.agree _ _ i (notMem_empty _) j (notMem_empty _) ?_
  rw [e t i,e u j,ng.1,ng.2]
  exact l

theorem two_sat (h : Lists F S P c₀) :
    (∃ assign, Assignment F S P ∅ assign) ↔ ∃ b, Solves F S P c₀ b :=
  ⟨fun ⟨_,m⟩ => bits_of_assignment h m,fun ⟨_,k⟩ => ⟨_,assignment_of_bits h k⟩⟩

end Representatives.Positions
