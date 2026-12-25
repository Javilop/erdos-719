module

public import ApexBatch

/-! Disjoint consecutive pairs on an interval and alternating vertex selections. -/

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

variable {v₀ : ℕ → α} {i₀ j₀ k₀ l₀ : ℕ}

variable {P₀ Q₀ : ℕ → Prop} {s₀ t₀ r₀ : ℕ}

def run (v : ℕ → α) (s k : ℕ) :=
  (range k).image (fun i => ({v (s+2*i),v (s+2*i+1)} : Row α))

def alternate (v : ℕ → α) (s k : ℕ) := (range k).image (fun i => v (s+2*i))

theorem alternate_size (v : ℕ → α) (s k : ℕ) : #(alternate v s k) ≤ k :=
  card_image_le.trans (card_range k).le

theorem alternate_in (v : ℕ → α) (p : s₀ ≤ i₀) (q : i₀ < s₀ + 2*k₀)
    (r : i₀ % 2 = s₀ % 2) : v i₀ ∈ alternate v s₀ k₀ :=
  mem_image.mpr ⟨(i₀-s₀)/2,mem_range.mpr (by omega),congrArg v (by omega)⟩

theorem run_in (v : ℕ → α) (p : s₀ ≤ i₀) (q : i₀ < s₀ + 2*k₀)
    (r : i₀ % 2 = s₀ % 2) : ({v i₀,v (i₀+1)} : Row α) ∈ run v s₀ k₀ := by
  refine mem_image.mpr ⟨(i₀-s₀)/2,mem_range.mpr (by omega),?_⟩
  rw [show s₀+2*((i₀-s₀)/2) = i₀ by omega]

structure Located (G : Family α) (v : ℕ → α) (n : ℕ)
    (J : Family α) (m : ℕ) (P : ℕ → Prop) : Prop where
  rows : Batch G J m
  located : ∀ x ∈ ground J, ∃ i < n, P i ∧ v i = x

theorem Line.run_located (h : Line D V n v₀) (u : D ⊆ G) (cut : s₀ + 2*k₀ ≤ n) :
    Located G v₀ n (run v₀ s₀ k₀) k₀ (fun i => s₀ ≤ i ∧ i < s₀ + 2*k₀) := by
  let f := fun i => ({v₀ (s₀+2*i),v₀ (s₀+2*i+1)} : Row α)
  have pick : ∀ i ∈ range k₀, ∀ x ∈ f i, ∃ j < n, s₀+2*i ≤ j ∧ j ≤ s₀+2*i+1 ∧ v₀ j = x := by
    intro i p x q
    have := mem_range.mp p
    rcases mem_insert.mp q with rfl | l
    · exact ⟨s₀+2*i,by omega,le_rfl,by omega,rfl⟩
    exact ⟨s₀+2*i+1,by omega,by omega,le_rfl,(mem_singleton.mp l).symm⟩
  have one : ∀ i ∈ range k₀, ∀ j ∈ range k₀, ∀ x ∈ f i, x ∈ f j → i = j := by
    intro i p j q x b e
    obtain ⟨u,i',r,s,w⟩ := pick _ p _ b
    obtain ⟨t,j',l,z,y⟩ := pick _ q _ e
    have := h.inj u i' t j' (w.trans y.symm)
    omega
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro _ m
    obtain ⟨i,p,rfl⟩ := mem_image.mp m
    have := mem_range.mp p
    exact u (h.edge (s₀+2*i) (by omega))
  · intro _ p _ q e
    obtain ⟨i,b,rfl⟩ := mem_image.mp p
    obtain ⟨j,l,rfl⟩ := mem_image.mp q
    apply disjoint_left.mpr
    intro x g u
    exact e (congrArg f (one i b j l x g u))
  · have inj : Set.InjOn f ↑(range k₀) := by
      intro i p j q e
      exact one _ p _ q _ (mem_insert_self _ _) (by rw [←e];exact mem_insert_self _ _)
    exact (card_image_of_injOn inj).trans (card_range _)
  intro x m
  obtain ⟨_,p,i⟩ := mem_ground.mp m
  obtain ⟨j,b,rfl⟩ := mem_image.mp p
  obtain ⟨u,l,r,s,w⟩ := pick j b x i
  have := mem_range.mp b
  exact ⟨u,l,⟨by omega,by omega⟩,w⟩

theorem Strip.run_located (h : Strip G a b n v₀) (cut : s₀ + 2*k₀ ≤ n) :
    Located G v₀ n (run v₀ s₀ k₀) k₀ (fun i => s₀ ≤ i ∧ i < s₀ + 2*k₀) :=
  h.path.run_located (induced_sub _ _) cut

end Representatives.Positions.Forests.ApexProof
