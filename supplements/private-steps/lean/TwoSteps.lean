/-
  Two private steps and covers in ranks at least three.
  Reachability test for two changed members (the four-set table).

  Rows are arbitrary elements of α and a packing is represented by
  its membership predicate. The proof uses no enumeration of sets
  or bound on the number of rows. The assumption needed at each
  intermediate state is saturation. Maximum packings have it.

  Javi Lopez, with OpenAI Codex (GPT-6), Lean 4.34.1.
-/
import Init

namespace PrivateSteps

abbrev State (α : Type) := α → Prop
variable {α : Type} {touch : α → α → Prop} {M N U : State α}

def Packing (touch : α → α → Prop) (N : State α) : Prop :=
  ∀ x y, N x → N y → x ≠ y → ¬ touch x y

def Saturated (touch : α → α → Prop) (M : State α) : Prop :=
  ∀ y, ¬ M y → ∃ x, M x ∧ touch y x

def Change (M N : State α) (a c : α) : Prop :=
  M a ∧ ¬ M c ∧ ∀ x, N x ↔ x = c ∨ (M x ∧ x ≠ a)

def Replacement (touch : α → α → Prop) (M : State α) (a c : α) : Prop :=
  M a ∧ ¬ M c ∧ touch c a ∧ ∀ x, M x → x ≠ a → ¬ touch c x

def Step (touch : α → α → Prop) (M N : State α) : Prop :=
  ∃ a c, Change M N a c ∧ Replacement touch M a c

def Two (M N : State α) (a b c d : α) : Prop :=
  a ≠ b ∧ c ≠ d ∧ M a ∧ M b ∧ ¬ M c ∧ ¬ M d ∧
  ∀ x, N x ↔ x = c ∨ x = d ∨ (M x ∧ x ≠ a ∧ x ≠ b)

theorem one {a c : α} (h : Change M N a c) (full : Saturated touch M)
    (pn : Packing touch N) : Step touch M N := by
  refine ⟨a,c,h,h.1,h.2.1,?_⟩
  have nc := (h.2.2 c).mpr (Or.inl rfl)
  have avoid : ∀ x, M x → x ≠ a → ¬ touch c x := by
    intro x hx ne
    have nx := (h.2.2 x).mpr (Or.inr ⟨hx,ne⟩)
    exact pn c x nc nx (fun e => h.2.1 (e.symm ▸ hx))
  obtain ⟨x,hx,t⟩ := full c h.2.1
  by_cases e : x = a
  · exact ⟨e ▸ t,avoid⟩
  · exact False.elim (avoid x hx e t)

variable {a b c d : α}

theorem Two.left (h : Two M N a b c d) : N c :=
  (h.2.2.2.2.2.2 c).mpr (Or.inl rfl)

theorem Two.right (h : Two M N a b c d) : N d :=
  (h.2.2.2.2.2.2 d).mpr (Or.inr (Or.inl rfl))

theorem Two.flipIn (h : Two M N a b c d) : Two M N a b d c := by
  obtain ⟨ab,cd,ma,mb,mc,md,eq⟩ := h
  refine ⟨ab,Ne.symm cd,ma,mb,md,mc,fun x => ?_⟩
  rw [eq x, or_left_comm]

theorem Two.flipOut (h : Two M N a b c d) : Two M N b a c d := by
  obtain ⟨ab,cd,ma,mb,mc,md,eq⟩ := h
  refine ⟨Ne.symm ab,cd,mb,ma,mc,md,fun x => ?_⟩
  rw [eq x, show ((x ≠ a) ∧ (x ≠ b)) ↔ ((x ≠ b) ∧ (x ≠ a)) from and_comm]

/-- If the first introduced member had disappeared, both final new
    members would equal the second introduced member. -/
theorem first_retained (h : Two M N a b c d) (x : Step touch M U)
    (y : Step touch U N) : ∃ r s, N s ∧ Replacement touch M r s := by
  obtain ⟨r,s,first,priv⟩ := x
  obtain ⟨u,v,second,_⟩ := y
  refine ⟨r,s,?_,priv⟩
  have us := (first.2.2 s).mpr (Or.inl rfl)
  by_cases keep : s ≠ u
  · exact (second.2.2 s).mpr (Or.inr ⟨us,keep⟩)
  · have lost : s = u := Classical.byContradiction keep
    have only : ∀ w, N w → ¬ M w → w = v := by
      intro w hw nw
      rcases (second.2.2 w).mp hw with e | ⟨uw,ne⟩
      · exact e
      · rcases (first.2.2 w).mp uw with e | ⟨mw,_⟩
        · exact False.elim (ne (e.trans lost))
        · exact False.elim (nw mw)
    have cv := only c h.left h.2.2.2.2.1
    have dv := only d h.right h.2.2.2.2.2.1
    exact False.elim (h.2.1 (cv.trans dv.symm))

theorem build (h : Two M N a b c d)
    (full : ∀ S, Step touch M S → Saturated touch S)
    (pn : Packing touch N) (p : Replacement touch M a c) :
    ∃ S, Step touch M S ∧ Step touch S N := by
  obtain ⟨ab,cd,ma,mb,mc,md,eq⟩ := h
  let S : State α := fun x => x = c ∨ (M x ∧ x ≠ a)
  have first : Step touch M S := ⟨a,c,⟨ma,mc,fun _ => Iff.rfl⟩,p⟩
  refine ⟨S,first,one (a:=b) (c:=d) ?_ (full S first) pn⟩
  refine ⟨Or.inr ⟨mb,Ne.symm ab⟩,?_,fun x => ?_⟩
  · rintro (e|⟨m,_⟩)
    · exact cd e.symm
    · exact md m
  · rw [eq x]
    constructor
    · rintro (e|e|⟨m,u,v⟩)
      · exact Or.inr ⟨Or.inl e,fun f => mc ((e.symm.trans f).symm ▸ mb)⟩
      · exact Or.inl e
      · exact Or.inr ⟨Or.inr ⟨m,u⟩,v⟩
    · rintro (e|⟨(e|⟨m,u⟩),v⟩)
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
      · exact Or.inr (Or.inr ⟨m,u,v⟩)

theorem from_left (h : Two M N a b c d)
    (full : ∀ S, Step touch M S → Saturated touch S)
    (pn : Packing touch N) {r : α} (p : Replacement touch M r c) :
    ∃ S, Step touch M S ∧ Step touch S N := by
  by_cases ra : r = a
  · exact build h full pn (ra ▸ p)
  by_cases rb : r = b
  · exact build h.flipOut full pn (rb ▸ p)
  have nr := (h.2.2.2.2.2.2 r).mpr (Or.inr (Or.inr ⟨p.1,ra,rb⟩))
  exact False.elim (pn c r h.left nr (fun e => p.2.1 (e.symm ▸ p.1)) p.2.2.1)

/-- For exactly two simultaneous changes, two steps suffice precisely
    when one of the new members was an original private replacement. -/
theorem two_steps_iff (h : Two M N a b c d)
    (full : ∀ S, Step touch M S → Saturated touch S)
    (pn : Packing touch N) :
    (∃ S, Step touch M S ∧ Step touch S N) ↔
      (∃ r s, N s ∧ Replacement touch M r s) := by
  constructor
  · rintro ⟨S,x,y⟩
    exact first_retained h x y
  · rintro ⟨r,s,ns,p⟩
    rcases (h.2.2.2.2.2.2 s).mp ns with e | e | ⟨m,_⟩
    · exact from_left h full pn (e ▸ p)
    · exact from_left h.flipIn full pn (e ▸ p)
    · exact False.elim (p.2.1 m)

#print axioms one
#print axioms first_retained
#print axioms two_steps_iff
end PrivateSteps
