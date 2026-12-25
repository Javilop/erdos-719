module

public import ComponentGain

/-! Two representatives per packed row suffice without a private-replacement test. With paired positions, it is enough to protect only the chosen representatives from one-sided contacts. -/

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

def Protected (F A : Family α) (J : Parts α) (mark : Row α → Row α) :=
  ∀ r ∈ A, ∀ t ∈ F, mark r ⊆ t → (¬∃ g ∈ J, Touch t g.1 ∧ Touch t g.2) →
    ∀ g ∈ J, Avoid t g.1 ∧ Avoid t g.2

theorem protected_shield (p : Input F A J) (h : Protected F A J mark) :
    Shield F (marked A mark) (foldAll J) := by
  intro i m t l a b g k x r
  obtain ⟨u,i,rfl⟩ := mem_image.mp m
  obtain ⟨j,q,rfl⟩ := mem_image.mp k
  have v := h _ i t l a (by rwa [←p.blocked]) _ q
  have e := ((p.pair _ q).sides p.size).mpr ⟨_,r,rfl⟩
  rw [mem_insert,mem_singleton] at e
  exact e.elim (fun d => d.symm ▸ v.1) (fun d => d.symm ▸ v.2)

theorem protected_alternative (p : Input F A J) (m : Marks A mark)
    (h : Protected F A J mark) : FullOutcome F (#A + #J) := by
  have q := shield_alternative (p.attach.attach m) (protected_shield p h)
  rwa [m.count,p.count] at q

theorem protected_bound (p : Input F A J) (m : Marks A mark)
    (h : Protected F A J mark) (n : #A + #J = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F :=
  (protected_alternative p m h).bound n

theorem marked_alternative (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (r : Marks A mark) : FullOutcome F #A := by
  have p : Input F A ∅ := ⟨o,m,by simp,l,by simp,by simp⟩
  have q := protected_alternative p r (by simp [Protected])
  rwa [card_empty,Nat.add_zero] at q

theorem hall_alternative (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (d : ∀ B ⊆ A, 2 * #B ≤ #(ground B)) : FullOutcome F #A := by
  obtain ⟨_,r⟩ := disjoint_iff.mpr d
  exact marked_alternative o m l r

theorem hall_bound (o : ∀ t ∈ F, #t = 4) (m : A ⊆ F) (l : Packing A)
    (d : ∀ B ⊆ A, 2 * #B ≤ #(ground B)) (n : #A = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F :=
  (hall_alternative o m l d).bound n

theorem hall_decomposition (h : C ⊆ W.powersetCard 3)
    (m : A ⊆ tetrahedra W C) (l : Packing A)
    (d : ∀ B ⊆ A, 2 * #B ≤ #(ground B)) (n : #A = packingNumber (tetrahedra W C)) :
    Decomposes W C :=
  from_cover h (hall_bound (fun _ i => (mem_tetra.mp i).2.1) m l d n)

end Representatives.Positions
