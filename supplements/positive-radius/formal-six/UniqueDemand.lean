module

public import UniqueExchange
import all PrivateDirections

/-! A target missed by the bases and unavoidable in all layouts must use exactly two columns. The remaining pair belongs to every base. -/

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


theorem Ready.hit (h : Ready Y I C k b) (g : Spread Y I C)
    (m : ¬ Hits (I.image Y.base) t) (n : ¬ Free Y I t) :
    #t = 4 → (cost Y I k ≤ 2 ∨ 2 ≤ #(marks Y I t)) →
    ∃ u ∈ I, k u ∈ t ∧ Touch 4 t (insert (k u) (Y.base u)) := by
  intro size bound
  have x : ∃ e ∈ layout Y I k b, Touch 4 t e.1 := by
    by_contra q
    have a : ∀ e ∈ layout Y I k b, Avoid 4 t e.1 :=
      fun e i => not_touch.mp (fun j => q ⟨e,i,j⟩)
    apply n
    rcases bound with l | l
    · exact cheap_free size h.available ((g.close _ _).trans l) a
    exact ⟨_,h.available,h.available.close.trans (by omega),a⟩
  obtain ⟨e,i,j⟩ := x
  obtain ⟨u,i',rfl⟩ := mem_image.mp i
  refine ⟨u,i',?_,j⟩
  by_contra ng
  apply m
  refine ⟨Y.base u,mem_image_of_mem _ i',?_⟩
  intro a l
  have d := h.assignment.maps _ i'
  by_contra q
  exact g.outside _ i' _ d ((touch_only (g.four i' d) (rev j)
    (mem_insert_of_mem l) q (mem_insert_self _ _) ng) ▸ l)

theorem Ready.selected (h : Ready Y I C k b) (g : Spread Y I C)
    (s : #t = 4) (m : ¬ Hits (I.image Y.base) t) (n : ¬ Free Y I t) (l : b ∈ t)
    (bound : cost Y I k ≤ 2 ∨ 2 ≤ #(marks Y I t)) :
    ∃ u ∈ I, k u ∈ t ∧ t.erase b ⊆ insert (k u) (Y.base u) ∧
      t \ {b,k u} ⊆ Y.base u := by
  obtain ⟨u,i,d,j⟩ := h.hit g m n s bound
  have a : b ∉ insert (k u) (Y.base u) := fun w =>
    (mem_insert.mp w).elim (h.assignment.spare _ i).symm (g.outside _ i _ h.assignment.member)
  have f : t.erase b ⊆ insert (k u) (Y.base u) := by
    intro x e
    obtain ⟨q,r⟩ := mem_erase.mp e
    exact by_contra fun ng => q (touch_only s j r ng l a)
  refine ⟨u,i,d,f,?_⟩
  intro x e
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at e
  exact (mem_insert.mp (f (mem_erase.mpr ⟨e.2.1,e.1⟩))).resolve_left e.2.2

theorem Ready.spatial (h : Ready Y I C k b) (g : Spread Y I C)
    (m : ¬ Hits (I.image Y.base) t) (i : u ∈ I) (l : t ∩ C ⊆ {b,k u})
    (bound : cost Y I k ≤ 2) :
    Light Y I t := by
  refine ⟨_,h.available,(g.close _ _).trans bound,cell Y k b u,mem_image_of_mem _ i,?_,?_,?_⟩
  · intro j
    apply m
    refine ⟨_,mem_image_of_mem _ i,?_⟩
    rw [j]
    exact subset_insert _ _
  · intro j
    apply m
    refine ⟨_,mem_image_of_mem _ i,?_⟩
    rw [j]
    exact subset_insert _ _
  intro e j n
  obtain ⟨v,j',rfl⟩ := mem_image.mp j
  apply not_touch.mp
  intro a
  have d := h.assignment.maps _ j'
  have r : k v ∈ t := by
    by_contra q
    apply m
    refine ⟨Y.base v,mem_image_of_mem _ j',?_⟩
    intro x hx
    by_contra ng
    exact g.outside _ j' _ d ((touch_only (g.four j' d) (rev a)
      (mem_insert_of_mem hx) ng (mem_insert_self _ _) q) ▸ hx)
  have p := l (mem_inter.mpr ⟨r,d⟩)
  have q := mem_singleton.mp ((mem_insert.mp p).resolve_left (h.assignment.spare _ j'))
  exact n (congrArg (cell Y k b) (h.assignment.inj j' i q))

theorem Ready.both (h : Ready Y I C k b) (i : u ∈ I)
    (d : b ∈ t) (e : k u ∈ t) (p : t.erase b ⊆ insert (k u) (Y.base u)) :
    ({b,k u} : Row α) ⊆ marks Y I t := by
  have w : cell Y k b u ∈ layout Y I k b := mem_image_of_mem _ i
  apply insert_subset
  · exact mem_marks.mpr ⟨d,_,h.available,_,Uses.first w,p⟩
  apply singleton_subset_iff.mpr
  refine mem_marks.mpr ⟨e,_,h.available,_,Uses.second w,?_⟩
  intro x l
  by_cases q : x = b
  · exact mem_insert.mpr (.inl q)
  obtain ⟨a,r⟩ := mem_erase.mp l
  exact mem_insert_of_mem ((mem_insert.mp (p (mem_erase.mpr ⟨q,r⟩))).resolve_left a)

end PrivateCover.Full.Unique
