module

public import UniqueSpare
import all PrivateDirections

/-! Exchanges with the free column suffice. One may prescribe both the new spare and the row receiving a specified other column. -/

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

variable [Nonempty α] {Y : Scene 4 F M}

variable {C : Row α} {k k' : Row α → α}


omit [Nonempty α] in
theorem Assignment.exchange (h : Assignment I C k b) (i : u ∈ I) :
    Assignment I C (Function.update k u b) (k u) := by
  constructor
  · intro v j
    by_cases q : v = u
    · subst v
      rw [Function.update_self]
      exact h.member
    rw [Function.update_of_ne q]
    exact h.maps _ j
  · intro v j w l e
    by_cases n : v = u
    · subst v
      rw [Function.update_self] at e
      by_cases m : w = u
      · exact m.symm
      rw [Function.update_of_ne m] at e
      exact False.elim (h.spare _ l e.symm)
    rw [Function.update_of_ne n] at e
    by_cases m : w = u
    · subst w
      rw [Function.update_self] at e
      exact False.elim (h.spare _ j e)
    rw [Function.update_of_ne m] at e
    exact h.inj j l e
  · exact h.maps _ i
  intro v j
  by_cases n : v = u
  · subst v
    rw [Function.update_self]
    exact (h.spare _ i).symm
  rw [Function.update_of_ne n]
  exact fun e => n (h.inj j i e)

theorem Ready.exchange (h : Ready Y I C k b) (g : Spread Y I C) (i : u ∈ I) :
    Ready Y I C (Function.update k u b) (k u) := by
  have a := h.assignment.exchange i
  refine ⟨a,h.available.extend ?_ (g.local_state a)⟩
  intro l m
  obtain ⟨v,j,rfl⟩ := mem_image.mp m
  refine ⟨cell Y k b v,mem_image_of_mem _ j,?_⟩
  by_cases n : v = u
  · exact .inr (by subst v; simp [cell])
  exact .inl (by simp [cell,Function.update_of_ne n])

theorem Ready.free (h : Ready Y I C k b) (g : Spread Y I C) (j : c ∈ C) :
    ∃ k', Ready Y I C k' c ∧ ∀ v ∈ I, k v ≠ c → k' v = k v := by
  have l := j
  rw [←h.assignment.all g.count,mem_insert,mem_image] at l
  rcases l with rfl | ⟨u,i,rfl⟩
  · exact ⟨_,h,fun _ _ _ => rfl⟩
  exact ⟨_,h.exchange g i,fun v _ n =>
    Function.update_of_ne (show v ≠ u from fun e => n (congrArg k e)) _ _⟩

theorem Ready.prescribe (h : Ready Y I C k b) (g : Spread Y I C) (j : c ∈ C)
    (l : d ∈ C) (n : c ≠ d) (i : u ∈ I) :
    ∃ k', Ready Y I C k' c ∧ k' u = d := by
  obtain ⟨k₁,r,_⟩ := h.free g l
  obtain ⟨k₂,p,x⟩ := (r.exchange g i).free g j
  have e : Function.update k₁ u d u = d := Function.update_self _ _ _
  exact ⟨k₂,p,(x _ i (by rw [e];exact n.symm)).trans e⟩

end PrivateCover.Full.Unique
