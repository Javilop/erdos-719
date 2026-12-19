/-
A density bound for arbitrary families of triples
Javi Lopez with OpenAI Codex (GPT-6). Lean 4.34.1 + Std.

The argument in Sections 15–17.1 gives the structural hypotheses.
One unit is 1/1200 of a degree. High records count transfers by
the degree and type of the recipient, including three rates for
medium points. Low records use the reciprocal counts.
-/
import Std
namespace SparseShadows

structure High where
  d : Nat
  six : Nat
  ordinary : Nat
  twoMedium : Nat
  largeI : Nat
  restrictedI : Nat
  plainI : Nat
  selected : Nat
  m15 : Nat
  m20 : Nat
  m60 : Nat

def lows (v : High) := v.six + v.ordinary + v.twoMedium + v.largeI +
    v.restrictedI + v.plainI + v.selected

def med (v : High) := v.m15 + v.m20 + v.m60

def medPay (v : High) := 15 * v.m15 + 20 * v.m20 + 60 * v.m60

def sent (v : High) : Nat := 315 * v.six + 492 * v.ordinary + 820 * v.twoMedium +
    630 * v.largeI + 585 * v.restrictedI + 615 * v.plainI +
    984 * v.selected + medPay v

def atEight (v : High) : Prop :=
  lows v ≤ 2 ∧ v.twoMedium = 0 ∧ v.largeI = 0 ∧
  v.restrictedI + v.plainI ≤ 1 ∧
  (0 < v.selected → lows v = 1 ∧ med v ≤ 4 ∧ v.m60 = 0) ∧
  (lows v = 2 →
    (0 < v.six → med v ≤ 4) ∧
    (0 < v.restrictedI + v.plainI →
      v.m20 + v.m60 = 0 ∧ med v ≤ 3 ∧
      (v.six = 0 → med v = 3 → v.restrictedI = 1)) ∧
    (v.six + v.restrictedI + v.plainI = 0 →
      med v ≤ 2 ∨ (med v ≤ 4 ∧ v.m60 = 0)))

def HighOK (v : High) : Prop :=
  8 ≤ v.d ∧ 2 * lows v < v.d ∧ lows v + med v ≤ v.d ∧
  (v.d = 8 → atEight v) ∧
  (v.d = 9 → lows v ≤ 3 ∧ v.twoMedium = 0) ∧
  (0 < v.selected + v.twoMedium → lows v + 7 ≤ v.d) ∧
  (0 < v.selected → lows v + med v + 3 ≤ v.d)

theorem upper (v : High) (h : HighOK v) : 8461 + sent v ≤ 1200 * v.d := by
  rcases h with ⟨hd,hs,hm,h8,h9,h7,h3⟩
  by_cases d8 : v.d = 8
  · have h := h8 d8
    clear h8 h9
    unfold atEight at h
    unfold sent medPay
    unfold lows med at *
    omega
  · clear h8
    unfold sent medPay
    unfold lows med at *
    omega

structure Low where
  d : Nat
  six : Nat
  ordinary : Nat
  twoMedium : Nat
  largeI : Nat
  restrictedI : Nat
  plainI : Nat
  selected : Nat

def got (v : Low) : Nat := 315 * v.six + 492 * v.ordinary + 820 * v.twoMedium +
    630 * v.largeI + 585 * v.restrictedI + 615 * v.plainI + 984 * v.selected

def LowOK (v : Low) : Prop :=
  (v.d = 6 ∧ 4 ≤ v.six) ∨ (v.d = 5 ∧
    (v.ordinary = 5 ∨ v.twoMedium = 3 ∨
    (v.selected = 1 ∧ v.ordinary = 3) ∨
    (v.largeI + v.plainI = 4) ∨ (v.restrictedI = 1 ∧ v.largeI = 3)))

theorem lower (v : Low) (h : LowOK v) : 8460 ≤ 1200 * v.d + got v := by
  unfold LowOK at h
  unfold got
  omega

def mediumReceipt (k : Nat) := if 4 ≤ k then 15*k else if k = 3 then 20*k else 60*k

theorem medium (k : Nat) (h : 0 < k) : 60 ≤ mediumReceipt k := by
  unfold mediumReceipt
  split
  · omega
  · split <;> omega

theorem highList (vs : List High) (h : ∀ v ∈ vs, HighOK v) :
    8461 * vs.length + (vs.map sent).sum ≤ 1200 * (vs.map High.d).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv := upper v (h v (by simp))
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem lowList (vs : List Low) (h : ∀ v ∈ vs, LowOK v) :
    8460 * vs.length ≤ 1200 * (vs.map Low.d).sum + (vs.map got).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv := lower v (h v (by simp))
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem mediumList (ks : List Nat) (h : ∀ k ∈ ks, 0 < k) :
    60 * ks.length ≤ (ks.map mediumReceipt).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hv := medium k (h k (by simp))
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Each paid edge contributes once at each end. The list M gives
    the numbers of high neighbours of the medium points. -/
theorem sumOfDegrees (H : List High) (L : List Low) (M : List Nat)
    (hh : ∀ v ∈ H, HighOK v) (hl : ∀ v ∈ L, LowOK v) (hm : ∀ k ∈ M, 0 < k)
    (nonempty : 0 < H.length)
    (transport : (H.map sent).sum = (L.map got).sum + (M.map mediumReceipt).sum) :
    141 * (H.length + L.length + M.length) <
      20 * ((H.map High.d).sum + (L.map Low.d).sum + 7 * M.length) := by
  have := highList H hh
  have := lowList L hl
  have := mediumList M hm
  omega

-- Without the medium rate restriction or the adjustment at type I.
example : ¬ (8461 + sent ⟨8,1,0,0,0,0,1,0,0,0,4⟩ ≤ 1200 * 8) := by decide +kernel
example : ¬ (8461 + sent ⟨8,0,1,0,0,0,1,0,3,0,0⟩ ≤ 1200 * 8) := by decide +kernel
example : ¬ (8461 + sent ⟨8,0,0,0,0,0,2,0,0,0,0⟩ ≤ 1200 * 8) := by decide +kernel
example : ¬ (8460 ≤ 1200 * 5 + got ⟨5,0,0,0,0,1,3,0⟩) := by decide +kernel

#print axioms upper
#print axioms lower
#print axioms medium
#print axioms sumOfDegrees
end SparseShadows
