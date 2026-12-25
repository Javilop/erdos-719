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

def cost (Y : Scene 4 F M) (I : Piece α) (k : Row α → α) :=
  #(I.filter (fun u => k u ≠ Y.drop u))

theorem cost_start (Y : Scene 4 F M) (I : Piece α) : cost Y I Y.drop = 0 := by
  simp [cost]

theorem cost_change (Y : Scene 4 F M) (I : Piece α) (k : Row α → α) (u : Row α) (b : α) :
    cost Y I (Function.update k u b) ≤ cost Y I k + 1 := by
  unfold cost
  apply le_trans _ (card_insert_le u _)
  apply card_le_card
  intro v m
  obtain ⟨i,f⟩ := mem_filter.mp m
  by_cases q : v = u
  · exact mem_insert.mpr (.inl q)
  rw [Function.update_of_ne q] at f
  exact mem_insert_of_mem (mem_filter.mpr ⟨i,f⟩)

theorem Spread.close (g : Spread Y I C) (k : Row α → α) (b : α) :
    #(I \ rows (layout Y I k b)) ≤ cost Y I k := by
  apply card_le_card
  intro u m
  obtain ⟨a,d⟩ := mem_sdiff.mp m
  refine mem_filter.mpr ⟨a,fun e => d ?_⟩
  apply mem_rows.mpr
  refine ⟨cell Y k b u,mem_image_of_mem _ a,?_⟩
  simp only [cell,e,Scene.base,insert_erase (Y.move (g.single a)).lost.1]

theorem Ready.exchange {m : ℕ} (h : Ready Y I C k b) (g : Spread Y I C) (i : u ∈ I)
    (l : cost Y I k ≤ m) (t : m < 3) :
    Ready Y I C (Function.update k u b) (k u) ∧ cost Y I (Function.update k u b) ≤ m+1 := by
  have a := h.assignment.exchange i
  have r := (cost_change Y I k u b).trans (Nat.succ_le_succ l)
  refine ⟨⟨a,h.available.extend ?_ (g.local_state a) ((g.close _ _).trans (r.trans t))⟩,r⟩
  intro l m
  obtain ⟨v,j,rfl⟩ := mem_image.mp m
  refine ⟨cell Y k b v,mem_image_of_mem _ j,?_⟩
  by_cases n : v = u
  · exact .inr (by subst v; simp [cell])
  exact .inl (by simp [cell,Function.update_of_ne n])

theorem Ready.free {m : ℕ} (h : Ready Y I C k b) (g : Spread Y I C) (j : c ∈ C)
    (l : cost Y I k ≤ m) (t : m < 3) :
    ∃ k', Ready Y I C k' c ∧ cost Y I k' ≤ m + 1 ∧ ∀ v ∈ I, k v ≠ c → k' v = k v := by
  have f := j
  rw [←h.assignment.all g.count,mem_insert,mem_image] at f
  rcases f with rfl | ⟨u,i,rfl⟩
  · exact ⟨_,h,by omega,fun _ _ _ => rfl⟩
  obtain ⟨r,s⟩ := h.exchange g i l t
  exact ⟨_,r,s,fun v _ n =>
    Function.update_of_ne (show v ≠ u from fun e => n (congrArg k e)) _ _⟩

theorem Ready.prescribe (h : Ready Y I C Y.drop b) (g : Spread Y I C) (j : c ∈ C)
    (l : d ∈ C) (n : c ≠ d) (i : u ∈ I) :
    ∃ k', Ready Y I C k' c ∧ k' u = d := by
  obtain ⟨k₁,r,c₁,_⟩ := h.free g l (cost_start _ _).le (by decide)
  obtain ⟨r₂,c₂⟩ := r.exchange g i c₁ (by decide)
  obtain ⟨k₂,p,_,x⟩ := r₂.free g j c₂ (by decide)
  have e : Function.update k₁ u d u = d := Function.update_self _ _ _
  exact ⟨k₂,p,(x _ i (by rw [e];exact n.symm)).trans e⟩

end PrivateCover.Full.Unique
