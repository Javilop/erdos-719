module

public import PositionPath

/-! Completing a longest non-backtracking trail produces an oriented cycle with inverse maps. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
variable {X Y Z : Finset α} {x y z : α} {f g : α → α}
  {G : α → α → Prop} [DecidableRel G]

omit [DecidableRel G] in
theorem Trail.extend (p : Trail G X Y f y) (a : z ≠ y) (r : G y z)
    (b : ∀ u ∈ Y, f u ≠ z) (c : ∀ u ∈ Y, f u = y → u ≠ z) :
    ∃ g, Oriented G (insert y Y) g ∧ g y = z ∧ ∀ u ∈ Y, g u = f u := by
  let g := Function.update f y z
  have k : g y = z := Function.update_self _ _ _
  have v : ∀ u ∈ Y, g u = f u := fun u m =>
    Function.update_of_ne (show u ≠ y from fun e => p.fresh (e ▸ m)) _ _
  refine ⟨g,⟨?_,?_,?_⟩,k,v⟩
  · intro u m
    rcases mem_insert.mp m with rfl | l
    · rw [k]
      exact r
    rw [v _ l]
    exact p.edges.edge u l
  · intro u m w l e
    rcases mem_insert.mp m with q | q <;> rcases mem_insert.mp l with t | t
    · exact q.trans t.symm
    · rw [q,k,v _ t] at e
      exact False.elim (b _ t e.symm)
    · rw [t,k,v _ q] at e
      exact False.elim (b _ q e)
    rw [v _ q,v _ t] at e
    exact p.edges.inject q t e
  intro u m l
  rcases mem_insert.mp m with q | q
  · rw [q,k] at l ⊢
    have d := (mem_insert.mp l).resolve_left a
    rw [v _ d]
    exact fun e => c _ d e rfl
  rw [v _ q] at l ⊢
  rcases mem_insert.mp l with t | t
  · rw [t,k]
    exact (c _ q t).symm
  rw [v _ t]
  exact p.edges.forward _ q t

theorem obtain_orbit (d : DegreeTwo G X) (s : ∀ a b, G a b → G b a)
    (n : ∀ x, ¬G x x) (l : X.Nonempty) (h : ¬HasLeaf G X) :
    ∃ Y ⊆ X, ∃ f g, Orbit G Y f g := by
  have two : ∀ x ∈ X, 1 < #(neighbours G X x) := fun x m =>
    lt_of_not_ge (fun e => h ⟨x,m,e⟩)
  let C := X.powerset.filter fun Y => ∃ f y, Trail G X Y f y
  have a : C.Nonempty := by
    obtain ⟨x,m⟩ := l
    obtain ⟨y,k,b⟩ := exists_mem_ne (two x m) x
    obtain ⟨p,q⟩ := mem_neighbours.mp k
    refine ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),
      fun _ => y,y,⟨?_,?_,?_⟩,singleton_subset_iff.mpr m,p,?_,⟨x,mem_singleton_self _,rfl⟩,?_⟩⟩
    · simpa only [mem_singleton,forall_eq] using q
    · exact fun _ u _ v _ => (mem_singleton.mp u).trans (mem_singleton.mp v).symm
    · exact fun _ _ i => False.elim (b (mem_singleton.mp i))
    · exact fun i => b (mem_singleton.mp i)
    exact fun _ _ => mem_insert_self _ _
  obtain ⟨Y,m,j⟩ := exists_maximal a
  obtain ⟨_,f,y,p⟩ := mem_filter.mp m
  obtain ⟨x,u,e⟩ := p.last
  obtain ⟨z,k,b⟩ := exists_mem_ne (two y p.terminal) x
  obtain ⟨v,r⟩ := mem_neighbours.mp k
  have q : z ≠ y := fun w => n y (w ▸ r)
  obtain ⟨g,i,t,o⟩ := p.extend q r (p.free d s u e v r q b)
    (fun _ l w h' => b (h'.symm.trans (p.edges.inject l u (w.trans e.symm))))
  have c := insert_subset p.terminal p.within
  have F : ∀ w ∈ insert y Y, g w ∈ insert z (insert y Y) := by
    intro w h'
    rcases mem_insert.mp h' with rfl | l
    · rw [t]
      exact mem_insert_self _ _
    rw [o _ l]
    exact mem_insert_of_mem (p.range _ l)
  have zmem : z ∈ insert y Y := by
    by_contra ng
    have e' : insert y Y ∈ C := mem_filter.mpr ⟨mem_powerset.mpr c,g,z,i,c,v,ng,
      ⟨y,mem_insert_self _ _,t⟩,F⟩
    exact p.fresh (j e' (subset_insert _ _) (mem_insert_self _ _))
  exact ⟨_,c,g,i.orbit (fun w h' => (insert_subset zmem (Subset.refl _)) (F w h'))
    ⟨_,mem_insert_self _ _⟩⟩

end Representatives.Positions
