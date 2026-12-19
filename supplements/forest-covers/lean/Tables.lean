/-
Forest covers of triples and four-sets
Javi Lopez with OpenAI Codex (GPT-6). Lean 4.34.1 + Std.

Semantic rules for the numerical tables. The predicates are arbitrary.
Lists count payments with repetitions, so taking their union can only help.
-/
import Std

namespace ForestCovers

variable {Row Label : Type}
variable (inc : Row → Label → Prop)

def disjoint (r s : Row) : Prop := ∀ l, inc r l → inc s l → False

/-- B is the boundary, Q the grants, M the available labels, and E the
    labels that must always be paid when used in a packing. -/
def bound (E : Label → Prop) (H : Row → Prop) (B Q M : Label → Prop)
    (score : Int) : Prop :=
  ∃ (p : List Row) (c : List Label),
    (∀ t ∈ p, H t) ∧
    p.Pairwise (disjoint inc) ∧
    (∀ t, H t → ∃ l, inc t l ∧ (l ∈ c ∨ Q l)) ∧
    (∀ t ∈ p, ∀ l, inc t l → B l → M l) ∧
    (∀ t ∈ p, ∀ l, inc t l → E l → l ∈ c ∨ Q l) ∧
    score + c.length ≤ 2 * (p.length : Int)

def reduction (G : Row → Prop) : Prop :=
  ∃ (p : List Row) (c : List Label),
    p ≠ [] ∧ (∀ t ∈ p, G t) ∧ p.Pairwise (disjoint inc) ∧
    c.length ≤ 2 * p.length ∧
    ∀ t ∈ p, ∀ u, G u → ∀ e, inc t e → inc u e → ∃ l ∈ c, inc u l

variable {inc} {E B Q M N : Label → Prop} {H K G : Row → Prop} {s t : Int}

/-- An entry may be replaced by any lower value. -/
theorem weaken (h : bound inc E H B Q M s) (h' : t ≤ s) :
    bound inc E H B Q M t := by
  obtain ⟨p,c,hp,d,a,b,e,k⟩ := h
  exact ⟨p,c,hp,d,a,b,e,by omega⟩

/-- Allow extra capacity, pay for additional grants, or forget labels.
    The second hypothesis is only needed on labels present in H. -/
theorem adjust {B' Q' : Label → Prop}
    (h : bound inc E H B Q M s) (paid : List Label)
    (charge : ∀ l, Q l → l ∈ paid ∨ Q' l)
    (free : ∀ r, H r → ∀ l, inc r l → B' l → (B l → M l) → N l) :
    bound inc E H B' Q' N (s - paid.length) := by
  obtain ⟨p,c,hp,d,a,b,e,k⟩ := h
  have move (l : Label) (hl : l ∈ c ∨ Q l) : l ∈ c ++ paid ∨ Q' l := by
    rcases hl with h1 | h2
    · exact Or.inl (List.mem_append.mpr (Or.inl h1))
    · rcases charge l h2 with h3 | h4
      · exact Or.inl (List.mem_append.mpr (Or.inr h3))
      · exact Or.inr h4
  refine ⟨p,c ++ paid,hp,d,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨l,i,j⟩ := a r hr
    exact ⟨l,i,move l j⟩
  · intro r hr l i x
    exact free r (hp r hr) l i x (b r hr l i)
  · intro r hr l i x
    exact move l (e r hr l i x)
  · rw [List.length_append]
    omega

/-- Add entries after splitting the available boundary capacity. -/
theorem join (a : bound inc E H B Q M s) (b : bound inc E K B Q N t)
    (meet : ∀ r, H r → ∀ u, K u → ∀ l, inc r l → inc u l → B l)
    (split : ∀ l, M l → N l → False) :
    bound inc E (fun r => H r ∨ K r) B Q (fun l => M l ∨ N l) (s + t) := by
  obtain ⟨p,c,hp,dp,ap,bp,ep,sp⟩ := a
  obtain ⟨q,d,hq,dq,aq,bq,eq,sq⟩ := b
  refine ⟨p ++ q,c ++ d,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with x | x
    · exact Or.inl (hp r x)
    · exact Or.inr (hq r x)
  · apply List.pairwise_append.mpr
    refine ⟨dp,dq,?_⟩
    intro r hr u hu l ir iu
    have right := meet r (hp r hr) u (hq u hu) l ir iu
    exact split l (bp r hr l ir right) (bq u hu l iu right)
  · intro r hr
    rcases hr with x | x
    · obtain ⟨l,i,y⟩ := ap r x
      exact ⟨l,i,y.imp_left (fun h => List.mem_append.mpr (Or.inl h))⟩
    · obtain ⟨l,i,y⟩ := aq r x
      exact ⟨l,i,y.imp_left (fun h => List.mem_append.mpr (Or.inr h))⟩
  · intro r hr l i x
    rcases List.mem_append.mp hr with y | y
    · exact Or.inl (bp r y l i x)
    · exact Or.inr (bq r y l i x)
  · intro r hr l i x
    rcases List.mem_append.mp hr with y | y
    · exact (ep r y l i x).imp_left (fun h => List.mem_append.mpr (Or.inl h))
    · exact (eq r y l i x).imp_left (fun h => List.mem_append.mpr (Or.inr h))
  · rw [List.length_append, List.length_append]
    omega

/-- At completion, every potential contact leaving the piece must be paid. -/
theorem finish (h : bound inc E H B Q M s) (paid : List Label)
    (cost : (paid.length : Int) ≤ s) (charge : ∀ l, Q l → l ∈ paid)
    (nonempty : ∃ t, H t) (inside : ∀ t, H t → G t)
    (outer : ∀ r, H r → ∀ u, G u → ¬ H u → ∀ l,
      inc r l → inc u l → E l ∨ (B l ∧ (M l → l ∈ paid))) :
    reduction inc G := by
  obtain ⟨p,c,hp,d,a,b,e,k⟩ := h
  have size : (c ++ paid).length ≤ 2 * p.length := by
    rw [List.length_append]
    omega
  have move (l : Label) (hl : l ∈ c ∨ Q l) : l ∈ c ++ paid :=
    List.mem_append.mpr (hl.imp_right (charge l))
  have covered (r : Row) (hr : H r) : ∃ l ∈ c ++ paid, inc r l := by
    obtain ⟨l,i,j⟩ := a r hr
    exact ⟨l,move l j,i⟩
  refine ⟨p,c ++ paid,?_,fun t ht => inside t (hp t ht),d,size,?_⟩
  · intro emp
    obtain ⟨r,hr⟩ := nonempty
    obtain ⟨l,hl,_⟩ := covered r hr
    have pos := List.length_pos_of_mem hl
    rw [emp, List.length_nil] at size
    omega
  · intro r hr u hu l ir iu
    by_cases h' : H u
    · exact covered u h'
    rcases outer r (hp r hr) u hu h' l ir iu with x | ⟨x,y⟩
    · exact ⟨l,move l (e r hr l ir x),iu⟩
    · exact ⟨l,List.mem_append.mpr (Or.inr (y (b r hr l ir x))),iu⟩

#print axioms weaken
#print axioms adjust
#print axioms join
#print axioms finish

end ForestCovers
