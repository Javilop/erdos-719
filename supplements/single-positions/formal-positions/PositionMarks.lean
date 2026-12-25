module

public import PositionHall

/-! Use one private point and one point from the matched edge. Reciprocal incidences would require the same matched edge twice. -/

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

omit [DecidableEq α] in
theorem Good.of_parts (s : ∀ t ∈ A, mark t ⊆ t) (k : ∀ t ∈ A, #(mark t) = 2)
    (n : NoRecip A mark) : Good A := ⟨_,one_way s k n,n⟩

theorem Good.of_assign {f : {t // t ∈ A} → Row α} (s : ∀ t, f t ⊆ t.val)
    (k : ∀ t, #(f t) = 2) (n : ∀ t u, t.val ≠ u.val →
      Disjoint (f t) u.val ∨ Disjoint (f u) t.val) : Good A := by
  let mark := fun t => if h : t ∈ A then f ⟨t,h⟩ else ∅
  apply Good.of_parts (mark := mark)
  · intro t h
    rw [show mark t = _ from dite_eq_left h]
    exact s _
  · intro t h
    rw [show mark t = _ from dite_eq_left h]
    exact k _
  intro t h u l d
  rw [show mark t = _ from dite_eq_left h,show mark u = _ from dite_eq_left l]
  exact n ⟨_,h⟩ ⟨_,l⟩ d

theorem avoid_if (m : t ∈ A) (l : u ∈ A) (n : t ≠ u)
    (a : x ∉ u) : Disjoint (insert x (solo A t)) u := by
  apply disjoint_left.mpr
  intro b i j
  rcases mem_insert.mp i with rfl | r
  · exact a j
  exact disjoint_left.mp (solo_away m l n) r j

theorem selected_good (o : Uniform A) (r : Reduced A)
    (c : #(uniquePts A) = #A) (q : frequent A = ∅) : Good A := by
  obtain ⟨f,i,j⟩ := matched_options o r q
  choose x h using fun t => mem_option.mp (j t)
  let m := fun t : {t // t ∈ A} => insert (x t) (solo A t.val)
  apply Good.of_assign (f := m)
  · intro t
    exact insert_subset (mem_sdiff.mp (h t).1).1 inter_subset_left
  · intro t
    rw [show m t = _ from rfl,card_insert_of_notMem (mem_sdiff.mp (h t).1).2,r.one c t.property]
  intro t u n
  by_cases a : x t ∈ u.val
  swap
  · exact .inl (avoid_if t.property u.property n a)
  right
  apply avoid_if u.property t.property n.symm
  intro b
  have v := option_size q t.property (j t)
  have w := option_size q u.property (j u)
  have e : u.val ∈ f t := by rw [←(h t).2];exact mem_uses.mpr ⟨u.property,a⟩
  have d : t.val ∈ f u := by rw [←(h u).2];exact mem_uses.mpr ⟨t.property,b⟩
  exact n (congrArg Subtype.val (i ((near_two v.1 e n v.2).trans (near_two d w.1 n w.2).symm)))

theorem Good.add (g : Good (A.erase t)) (k : 2 ≤ #(solo A t)) (m : t ∈ A) : Good A := by
  obtain ⟨f,u,v⟩ := g
  obtain ⟨E,s,d⟩ := exists_subset_card_eq k
  let e := Function.update f t E
  apply Good.of_parts (mark := e)
  · intro w j
    by_cases h : w = t
    · subst w
      simp only [e,Function.update_self]
      exact s.trans inter_subset_left
    rw [show e w = f w from Function.update_of_ne h _ _]
    exact u.subset _ (mem_erase.mpr ⟨h,j⟩)
  · intro w j
    by_cases h : w = t
    · subst w
      simpa only [e,Function.update_self] using d
    rw [show e w = f w from Function.update_of_ne h _ _]
    exact u.size _ (mem_erase.mpr ⟨h,j⟩)
  intro w j z b n
  by_cases h : w = t
  · subst w
    left
    simp only [e,Function.update_self]
    exact Disjoint.mono_left s (solo_away m b n)
  by_cases l : z = t
  · subst z
    right
    simp only [e,Function.update_self]
    exact Disjoint.mono_left s (solo_away m j n.symm)
  rw [show e w = f w from Function.update_of_ne h _ _,
    show e z = f z from Function.update_of_ne l _ _]
  exact v _ (mem_erase.mpr ⟨h,j⟩) _ (mem_erase.mpr ⟨l,b⟩) n

end Representatives.Positions
