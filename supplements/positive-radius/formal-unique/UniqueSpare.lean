module

public import UniqueColumns
import all PrivateDirections

/-! Freeing one column preserves all possible internal contacts between the new private options. -/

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


def cell (Y : Scene 4 F M) (k : Row α → α) (b : α) (u : Row α) : Entry α :=
  (insert (k u) (Y.base u),insert b (Y.base u))

def layout (Y : Scene 4 F M) (I : Piece α) (k : Row α → α) (b : α) :=
  I.image (cell Y k b)

theorem Spread.valid (g : Spread Y I C) (h : Assignment I C k b) :
    Valid F (layout Y I k b) := by
  constructor
  · intro l m
    obtain ⟨u,i,rfl⟩ := mem_image.mp m
    have d := h.maps _ i
    refine ⟨(g.choices _ i _ d).1,(g.choices _ i _ h.member).1,?_,?_⟩
    · intro e
      change insert (k u) (Y.base u) = insert b (Y.base u) at e
      have m : k u ∈ insert b (Y.base u) := e ▸ mem_insert_self _ _
      exact (mem_insert.mp m).elim (h.spare _ i) (g.outside _ i _ d)
    apply touch_except (g.four i d) (k u)
    intro x m p
    exact mem_insert_of_mem ((mem_insert.mp m).resolve_left p)
  · intro x l y m n
    obtain ⟨u,i,rfl⟩ := mem_image.mp l
    obtain ⟨v,j,rfl⟩ := mem_image.mp m
    have e : u ≠ v := fun f => n (congrArg (cell Y k b) f)
    exact g.different i j e (h.maps _ i) (h.maps _ j) (fun d => e (h.inj i j d))
  intro x l y m n
  obtain ⟨u,i,rfl⟩ := mem_image.mp l
  obtain ⟨v,j,rfl⟩ := mem_image.mp m
  exact g.different i j (fun f => n (congrArg (cell Y k b) f))
    h.member (h.maps _ j) (h.spare _ j).symm

theorem Spread.local_state (g : Spread Y I C) (h : Assignment I C k b) :
    LocalState Y I (layout Y I k b) := by
  have v := g.valid h
  have c : #(layout Y I k b) = #I := by
    apply card_image_of_injOn
    intro u i z j e
    have l := (Prod.mk.inj e).1
    change insert (k u) (Y.base u) = insert (k z) (Y.base z) at l
    have m : k u ∈ insert (k z) (Y.base z) := l ▸ mem_insert_self _ _
    exact h.inj i j ((mem_insert.mp m).resolve_right (g.outside _ j _ (h.maps _ i)))
  refine ⟨v,c,?_,?_⟩
  · rintro p ⟨x,l,d⟩
    obtain ⟨u,i,rfl⟩ := mem_image.mp l
    rcases d with rfl | rfl
    · exact g.choices _ i _ (h.maps _ i)
    exact g.choices _ i _ h.member
  have full : meet (layout Y I k b) = (layout Y I k b) ×ˢ (layout Y I k b) := by
    apply filter_true_of_mem
    intro x m
    obtain ⟨a,d⟩ := x
    obtain ⟨i,j⟩ := mem_product.mp m
    obtain ⟨p,l,rfl⟩ := mem_image.mp i
    obtain ⟨q,f,rfl⟩ := mem_image.mp j
    exact g.shared l f h.member
  unfold score
  rw [full,card_product,c]
  exact (card_filter_le _ _).trans (by rw [card_product,initial_count])

structure Ready (Y : Scene 4 F M) (I : Piece α) (C : Row α)
    (k : Row α → α) (b : α) : Prop where
  assignment : Assignment I C k b
  available : Available Y I (layout Y I k b)

theorem Spread.start (g : Spread Y I C) (a : Assignment I C Y.drop b)
    (j : ∀ u ∈ I, Y.tip u = b) : Ready Y I C Y.drop b := by
  refine ⟨a,?_⟩
  have e : layout Y I Y.drop b = initial Y I := by
    apply image_congr
    intro u i
    have m := Y.move (g.single i)
    dsimp only [cell,Scene.base]
    rw [insert_erase m.lost.1,←j _ i,←m.build]
  rw [e]
  exact walk_init _ _

omit [Nonempty α] in
theorem Assignment.all (h : Assignment I C k b) (d : #C = #I + 1) :
    insert b (I.image k) = C := by
  have n : b ∉ I.image k := fun l => by
    obtain ⟨u,i,e⟩ := mem_image.mp l
    exact h.spare _ i e
  apply eq_of_subset_of_card_le
  · exact insert_subset h.member (image_subset_iff.mpr h.maps)
  rw [card_insert_of_notMem n,card_image_of_injOn h.inj,d]

end PrivateCover.Full.Unique
