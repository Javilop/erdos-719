module

public import RepMixed
public import RepMain

/-! For the compatibility theorem, strengthen ordinary purchases to pay every head. Labelled groups with three heads retain exactly their previous obligations. -/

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

def AllHeads (S : Parts α) (g : Part α) (C : Family α) :=
  ∀ i ∈ heads S g, Paid C i (g.1 \ i.1)

def Dense (F : Family α) (S P : Parts α) (g : Part α) (C : Family α) :=
  Done F S P g C ∧ (¬Label S g → AllHeads S g C)

theorem Dense.mono (h : Dense F S P g A) (s : A ⊆ C) : Dense F S P g C :=
  ⟨h.1.mono s,fun n _ m => (h.2 n _ m).mono s⟩

theorem Dense.labelled (h : Done F S P g A) (l : Label S g) : Dense F S P g A :=
  ⟨h,fun n => False.elim (n l)⟩

theorem Dense.pay (r : Held S g C)
    (l : ∀ i ∈ S, i.1 ⊆ g.1 → Paid C i g.2) (m : AllHeads S g C) : Dense F S P g C :=
  ⟨⟨r,served_from l (fun _ z => m _ (mem_demand.mp z).1)⟩,fun _ => m⟩

theorem Dense.free (r : Held S g C)
    (l : BaseFree S g) (m : AllHeads S g C) : Dense F S P g C :=
  Dense.pay r (fun _ i j => False.elim (l _ i j)) m

theorem any_head (o : Product F S P) (h : g ∈ P) (m : i ∈ heads S g) :
    ∃ t, #t = 3 ∧ ∀ C, t ∈ C → Paid C i (g.1 \ i.1) := by
  have v := o.single _ (head_sub _ _ m)
  have q : ¬g.1 ⊆ i.1 := by
    intro l
    have := card_le_card l
    rw [(o.pair _ h).core,v.left] at this
    omega
  obtain ⟨x,e,d⟩ := not_subset.mp q
  exact ⟨_,insert_face v.left d,fun _ l => ⟨x,mem_sdiff.mpr ⟨e,d⟩,l⟩⟩

theorem unique_head_payment (o : Product F S P) (h : g ∈ P)
    (a : x ∈ g.1) (k : y ∈ g.2) (w : ∀ i ∈ heads S g, x ∈ i.1) :
    ∃ C, Budget C 2 ∧ Held S g C ∧ AllHeads S g C ∧ insert y (g.1.erase x) ∈ C := by
  have p := o.pair _ h
  by_cases q : (heads S g).Nonempty
  swap
  · exact ⟨_,⟨p.both_faces a k,card_le_two⟩,prescribed S a k,
      fun _ l => False.elim (q ⟨_,l⟩),mem_insert_self _ _⟩
  obtain ⟨i,m⟩ := q
  obtain ⟨t,c,d⟩ := any_head o h m
  refine ⟨_,Budget.two (p.tip a k) c,?_,?_,mem_insert_self _ _⟩
  · intro z _
    by_cases n : x = z
    · subst z
      exact exact_quad k (mem_insert_self _ _)
    exact head_payment m (w _ m) a z n
  intro j l
  obtain rfl := o.rep_unique (head_sub _ _ m) (head_sub _ _ l) (w _ m) (w _ l)
  exact d _ (by simp)

theorem dense_base (o : Product F S P) (h : g ∈ P) (m : i ∈ S) (s : i.1 ⊆ g.1) :
    ∃ C, Budget C 2 ∧ Dense F S P g C := by
  have p := o.pair _ h
  obtain ⟨a,e,_,q⟩ := p.omitted (o.single _ m).left s
  obtain ⟨x,k⟩ := p.has_end
  have eligible : ∀ j ∈ heads S g, a ∈ j.1 := by
    intro j l
    obtain ⟨b,t,u⟩ := anchor (mem_heads.mp l).1
    have w : b = a := by_contra fun ng =>
      exclude_both o h m s l u (q ▸ mem_erase.mpr ⟨ng,t⟩)
    exact w ▸ u
  obtain ⟨C,c,d,g',v⟩ := unique_head_payment o h e k eligible
  refine ⟨_,c,Dense.pay d ?_ g'⟩
  intro j l f
  rw [←unique_base o h m l s f]
  exact ⟨x,k,by rwa [←q]⟩

end Representatives.Positions
