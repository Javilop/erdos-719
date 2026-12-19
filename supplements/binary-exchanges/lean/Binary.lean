import Std

/-!
Binary changes of induced simplex families.
Javi Lopez, with OpenAI Codex. MIT licence.
The relation bad q i j records whether setting the first and second
blocks incident with the potential row q to i and j creates a new row.
Use the same block twice for a unary prohibition. Constant rows can be
discarded. No graph finiteness hypothesis is required here.
-/

namespace BinaryChanges

section Closure

variable {V R : Type} (fst snd : R → V) (bad : R → Bool → Bool → Prop)
    (seed X : V → Prop)

def Consistent (X : V → Prop) (v : V) (i : Bool) : Prop :=
  X v ↔ i = true

def Safe : Prop :=
  ∀ q i j, bad q i j → Consistent X (fst q) i → ¬ Consistent X (snd q) j

def Arc (x y : V) : Prop :=
  (∃ q, fst q = x ∧ snd q = y ∧ bad q true false) ∨
  (∃ q, fst q = y ∧ snd q = x ∧ bad q false true)

def Closed : Prop := ∀ x y, Arc fst snd bad x y → X x → X y

def Clean : Prop :=
  ∀ q, bad q true true → X (fst q) → ¬ X (snd q)

theorem sat [DecidablePred X] (empty : ∀ q, ¬ bad q false false) :
    Safe fst snd bad X ↔ Closed fst snd bad X ∧ Clean fst snd bad X := by
  constructor
  · intro h
    constructor
    · intro x y hxy hx
      by_cases hy : X y
      · exact hy
      rcases hxy with ⟨q,rfl,rfl,hq⟩ | ⟨q,rfl,rfl,hq⟩
      · exact False.elim (h q true false hq
          ⟨fun _ => rfl, fun _ => hx⟩
          ⟨fun hh => False.elim (hy hh), fun e => by contradiction⟩)
      · exact False.elim (h q false true hq
          ⟨fun hh => False.elim (hy hh), fun e => by contradiction⟩
          ⟨fun _ => rfl, fun _ => hx⟩)
    · intro q hq hx hy
      exact h q true true hq ⟨fun _ => rfl,fun _ => hx⟩ ⟨fun _ => rfl,fun _ => hy⟩
  · rintro ⟨cl,ok⟩ q i j hq hi hj
    cases i <;> cases j
    · exact empty q hq
    · have h := cl _ _ (.inr ⟨q,rfl,rfl,hq⟩) (hj.mpr rfl)
      cases hi.mp h
    · have h := cl _ _ (.inl ⟨q,rfl,rfl,hq⟩) (hi.mpr rfl)
      cases hj.mp h
    · exact ok q hq (hi.mpr rfl) (hj.mpr rfl)

inductive Reach : V → Prop
  | start (x : V) : seed x → Reach x
  | step (x y : V) : Reach x → Arc fst snd bad x y → Reach y

theorem least (cl : Closed fst snd bad X) (sub : ∀ x, seed x → X x) :
    ∀ x, Reach fst snd bad seed x → X x := by
  intro x hx
  induction hx with
  | start x h => exact sub x h
  | step x y _ a ih => exact cl x y a ih

theorem criterion (empty : ∀ q, ¬ bad q false false) :
    (∃ X, Safe fst snd bad X ∧ ∀ x, seed x → X x) ↔
    Clean fst snd bad (Reach fst snd bad seed) := by
  classical
  constructor
  · rintro ⟨X,h,sub⟩
    obtain ⟨cl,ok⟩ := (sat fst snd bad X empty).mp h
    have comp := least fst snd bad seed X cl sub
    intro q hq hx hy
    exact ok q hq (comp _ hx) (comp _ hy)
  · intro ok
    refine ⟨Reach fst snd bad seed, ?_, fun x hx => .start x hx⟩
    exact (sat fst snd bad _ empty).mpr ⟨fun x y edge hx => .step x y hx edge,ok⟩

#print axioms sat
#print axioms least
#print axioms criterion

end Closure

/-- All variables except the signed balance are cardinalities.
The assumptions are the obstruction counts established by the construction. -/
theorem rigidity (o h z f l b q ell : Int)
    (hh : 0 ≤ h) (hz : 0 ≤ z)
    (disj : h + z ≤ o)
    (first : 4 * l ≤ o) (second : 8 * f ≤ o)
    (third : 99 * ell ≤ 2 * h)
    (fourth : 8 * q ≤ z) (fifth : 2 * b ≤ 8 * q + h) :
    12 * (ell + b + l + f - o) ≤ -o := by
  omega

/-- The extension of a row caught at a deleted face meets one of
the face's cores. Each of the old completions supplies a different
deleted face. Here incidence and uniqueness are abstract premises. -/
theorem witness {R F : Type} (inc : R → F → Prop)
    (H K : F → Prop)
    (unique : ∀ q p f g, inc q f → inc p f → inc q g → inc p g → g ≠ f → q = p)
    (f : F) (kept : K f)
    (blocked : ∀ q, inc q f → (∀ g, inc q g → g ≠ f → H g) →
      ∃ g, inc q g ∧ ¬ K g) :
    (∀ q, inc q f → (∀ g, inc q g → g ≠ f → H g) →
      ∃ g, inc q g ∧ H g ∧ ¬ K g) ∧
    ∀ q p g, inc q f → inc p f → inc q g → inc p g → ¬ K g → q = p := by
  constructor
  · intro q hq old
    obtain ⟨g, hg, del⟩ := blocked q hq old
    have ne : g ≠ f := by
      intro e
      exact del (e.symm ▸ kept)
    exact ⟨g, hg, old g hg ne, del⟩
  · intro q p g hq hp hqg hpg del
    exact unique q p f g hq hp hqg hpg (fun e => del (e.symm ▸ kept))

/-- If the sum of local savings exceeds the cost of overlaps, a change
with a heavy core cannot meet the packing budget. This is the counting
step after the heavy cores have been chosen. -/
theorem aggregate (r j₀ j₁ j₂ d w total err margin : Int)
    (hr : 0 ≤ r) (hj : 0 ≤ j₀) (few : j₂ ≤ err)
    (charge : (r+1)*j₀ + (r-1)*j₁ + total ≤ d + err)
    (saving : j₁+w+margin ≤ total)
    (strict : (r+1)*err < margin) :
    r*(j₀+j₁+j₂)+w < d := by
  have t := Int.mul_le_mul_of_nonneg_left few hr
  rw [Int.add_mul, Int.one_mul, Int.sub_mul, Int.one_mul] at charge
  rw [Int.add_mul, Int.one_mul] at strict
  rw [Int.mul_add, Int.mul_add]
  omega

/-- The arithmetic comparison for a lifted packing with at least two
erased labels per packed row. -/
theorem lift (r h k m n j : Int)
    (rank : 2 ≤ r) (faces : h - (r - 1) * j ≤ k) (packing : n + j ≤ m) :
    h - r * m + j ≤ k - r * n := by
  have t := Int.mul_le_mul_of_nonneg_left packing (show 0 ≤ r by omega)
  rw [Int.mul_add] at t
  rw [Int.sub_mul, Int.one_mul] at faces
  omega

#print axioms witness
#print axioms rigidity
#print axioms aggregate
#print axioms lift
end BinaryChanges

namespace BinaryChanges

/-- Multiply O, B+L+F, G-P and E by kappa. The number z of new rows
is unscaled. The three conclusions bound deletions, imbalance and cost
outside the graph of source and destination faces. -/
theorem perturbed (o a d z E : Int) (ho : 0 ≤ o) (hz : 0 ≤ z)
    (gross : 8*a ≤ 7*o + 16*z) (net : 99*d ≤ o + 198*z)
    (size : E = o - a - d + 5*z) :
    o + 12*z ≤ 12*E ∧ -d ≤ E ∧ o + a ≤ 24*E := by
  omega

/-- The smaller side of the cut is scaled by b, so k*w has the
same scaling as o, a and E. Edge counts e and m are unscaled. -/
theorem routed (o a z E m e w k : Int) (hk : 0 ≤ k) (hz : 0 ≤ z)
    (cost : o + 12*z ≤ 12*E) (outside : o + a ≤ 24*E)
    (ho : 0 ≤ o) (blocks : m ≤ 2*o + z) (cut : e ≤ 2*m + 2*E)
    (paths : w ≤ 8*e) :
    k*w + o + a ≤ (24 + 416*k)*E := by
  have hw : w ≤ 416*E := by omega
  have h := Int.mul_le_mul_of_nonneg_left hw hk
  rw [Int.mul_left_comm k 416 E] at h
  rw [Int.add_mul, Int.mul_assoc 416 k E]
  omega

#print axioms perturbed
#print axioms routed
end BinaryChanges
