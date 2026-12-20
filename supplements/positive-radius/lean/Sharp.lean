/-
  Sharp examples for the unique replacement theorem.
  Javi Lopez, with OpenAI Codex (GPT-6). Lean 4.34.1, Standard Library.

  Bit i represents point i, for i in {0,...,6}.
  In Mixed the rows, in the order of the mixed line of the local table, are
  0123 0156 0346 0124 0145 0246 0125 0126 0134 0135 0136 0146 0234 0236.
  In Induced we use all pairs on 23456 joined to 01,
  together with 0234 and 1234. We check the full clique family of the shadow.
-/
import Std

namespace PrivateReplacements.Sharp

abbrev Row := BitVec 7
def points : List Row := [1,2,4,8,16,32,64]
def faces (x : Row) : List Row :=
  (points.filter (fun b => (b &&& x) != 0)).map (fun b => x ^^^ b)
def touches (x y : Row) : Bool := (x &&& y).cpop ≥ 3#7
def Covers (payments family : List Row) : Prop :=
  ∀ x ∈ family, ∃ t ∈ payments, t ∈ faces x

def enough : Nat → List Row → Bool
  | 0, xs => xs.isEmpty
  | _+1, [] => true
  | n+1, x::xs => (faces x).any fun t =>
      enough n (xs.filter fun y => !(faces y).contains t)

/-- A list of at most n payments covering all rows gives a successful
    path in the first-uncovered-row recursion. -/
theorem completeness (n : Nat) (L S : List Row) (h : Covers L S) (cost : L.length ≤ n) :
    enough n S = true := by
  induction n generalizing L S with
  | zero =>
    have hl : L = [] := by simpa using cost
    subst L
    cases S with
    | nil => rfl
    | cons x xs =>
      obtain ⟨t,ht,_⟩ := h x (by simp)
      simp at ht
  | succ n ih =>
    cases S with
    | nil => rfl
    | cons x xs =>
      obtain ⟨t,ht,hx⟩ := h x (by simp)
      rw [enough, List.any_eq_true]
      refine ⟨t,hx,ih (L.erase t) _ ?_ ?_⟩
      · intro y hy
        obtain ⟨hy',notin⟩ := List.mem_filter.mp hy
        obtain ⟨u,hu,face⟩ := h y (by simp [hy'])
        have hne : t ≠ u := by
          intro e
          subst u
          simp [face] at notin
        exact ⟨u,(List.mem_erase_of_ne hne.symm).mpr hu,face⟩
      · rw [List.length_erase_of_mem ht]
        omega

def pack₃ (F : List Row) (a b c : Row) : Prop :=
  a ∈ F ∧ b ∈ F ∧ c ∈ F ∧
  touches a b = false ∧ touches a c = false ∧ touches b c = false

def extensions (F : List Row) (a b : Row) : List Row :=
  F.filter fun c => !touches a c && !touches b c

def pairCheck (F : List Row) (a b : Row) : Bool :=
  let es := extensions F a b
  touches a b || es.isEmpty ||
    (es.length == 2 && es.all fun r => es.all fun s => touches r s)

set_option maxHeartbeats 1500000

def Good (F : List Row) : Prop := F.all (fun a => F.all (pairCheck F a)) = true

theorem two_extensions {F : List Row} (all_pairs : Good F) {a b c : Row} (h : pack₃ F a b c) :
    (extensions F a b).length = 2 ∧
    ∀ x ∈ extensions F a b, ∀ y ∈ extensions F a b, touches x y = true := by
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := h
  have hc' : c ∈ extensions F a b := by simp [extensions,hc,hac,hbc]
  have ne : extensions F a b ≠ [] := List.ne_nil_of_mem hc'
  have test := List.all_eq_true.mp (List.all_eq_true.mp all_pairs a ha) b hb
  simpa [pairCheck,hab,ne] using test

/-- No fourth packed row can be appended to any packed triple. -/
theorem no_fourth {F : List Row} (all_pairs : Good F) {a b c d : Row} (h : pack₃ F a b c) (hd : d ∈ F)
    (had : touches a d = false) (hbd : touches b d = false) :
    touches c d = true := by
  apply (two_extensions all_pairs h).2
  · exact List.mem_filter.mpr ⟨h.2.2.1,by simp [h.2.2.2.2.1,h.2.2.2.2.2]⟩
  · simp [extensions,hd,had,hbd]

/-- Every maximum packing has one alternative at its third position.
    The position is arbitrary because the packing is an ordered triple. -/
theorem unique_replacement {F : List Row} (all_pairs : Good F) {a b c : Row} (h : pack₃ F a b c) :
    ((extensions F a b).erase c).length = 1 := by
  have hc : c ∈ extensions F a b := by
    exact List.mem_filter.mpr ⟨h.2.2.1,by simp [h.2.2.2.2.1,h.2.2.2.2.2]⟩
  rw [List.length_erase_of_mem hc, (two_extensions all_pairs h).1]

theorem five_needed {F : List Row} (four_fail : enough 4 F = false) (L : List Row) (h : Covers L F) : 5 ≤ L.length := by
  by_cases hs : 5 ≤ L.length
  · exact hs
  have ok := completeness 4 L F h (by omega)
  rw [four_fail] at ok
  contradiction

namespace Mixed

def F : List Row := [15, 99, 89, 23, 51, 85, 39, 71, 27, 43, 75, 83, 29, 77]

theorem rows_correct : F.Nodup ∧ F.length = 14 ∧
    F.all (fun r => r.cpop == 4#7 && (faces r).length == 4 &&
      (faces r).all (fun t => t.cpop == 3#7 && (r &&& t) == t)) = true := by
  decide +kernel

theorem witness : pack₃ F 15 99 89 := by
  unfold pack₃
  decide +kernel

theorem all_pairs : Good F := by
  unfold Good
  decide +kernel

theorem maximum {a b c d : Row} (h : pack₃ F a b c) (hd : d ∈ F)
    (had : touches a d = false) (hbd : touches b d = false) :
    touches c d = true :=
  no_fourth all_pairs h hd had hbd

theorem unique {a b c : Row} (h : pack₃ F a b c) :
    ((extensions F a b).erase c).length = 1 :=
  unique_replacement all_pairs h

theorem lower (L : List Row) (h : Covers L F) : 5 ≤ L.length :=
  five_needed (by decide +kernel) L h

def five : List Row := [25, 35, 21, 13, 67]
theorem upper : five.length = 5 ∧ Covers five F := by
  have h : F.all (fun x => five.any fun t => (faces x).contains t) = true := by
    decide +kernel
  exact ⟨rfl,by simpa [Covers] using h⟩

#print axioms rows_correct
#print axioms witness
#print axioms maximum
#print axioms unique
#print axioms lower
#print axioms upper

end Mixed

namespace Induced

def F : List Row := [15, 23, 39, 71, 27, 43, 75, 51, 83, 99, 29, 30]

theorem rows_correct : F.Nodup ∧ F.length = 12 ∧
    F.all (fun r => r.cpop == 4#7 && (faces r).length == 4 &&
      (faces r).all (fun t => t.cpop == 3#7 && (r &&& t) == t)) = true := by
  decide +kernel

theorem witness : pack₃ F 39 75 29 := by
  unfold pack₃
  decide +kernel

theorem all_pairs : Good F := by
  unfold Good
  decide +kernel

theorem maximum {a b c d : Row} (h : pack₃ F a b c) (hd : d ∈ F)
    (had : touches a d = false) (hbd : touches b d = false) :
    touches c d = true :=
  no_fourth all_pairs h hd had hbd

theorem unique {a b c : Row} (h : pack₃ F a b c) :
    ((extensions F a b).erase c).length = 1 :=
  unique_replacement all_pairs h

theorem lower (L : List Row) (h : Covers L F) : 5 ≤ L.length :=
  five_needed (by decide +kernel) L h

def five : List Row := [7, 11, 19, 35, 28]
theorem upper : five.length = 5 ∧ Covers five F := by
  have h : F.all (fun x => five.any fun t => (faces x).contains t) = true := by
    decide +kernel
  exact ⟨rfl,by simpa [Covers] using h⟩

#print axioms rows_correct
#print axioms witness
#print axioms maximum
#print axioms unique
#print axioms lower
#print axioms upper

def H : List Row := (F.flatMap faces).eraseDups

theorem shadow : H.Nodup ∧ H.length = 26 ∧ H.all (fun r => r.cpop == 3#7) = true := by
  decide +kernel

def masks : List Row := List.ofFn (@BitVec.ofFin 7)

theorem clique_family (r : Row) (hr : r.cpop = 4#7) :
    (∀ t ∈ faces r, t ∈ H) ↔ r ∈ F := by
  have h : masks.all (fun x => x.cpop != 4#7 ||
      ((faces x).all (H.contains ·) == F.contains x)) = true := by
    decide +kernel
  have mr : r ∈ masks := List.mem_ofFn.mpr ⟨r.toFin, rfl⟩
  have ht := List.all_eq_true.mp h r mr
  have he : (faces r).all (H.contains ·) = F.contains r := by
    simpa [hr] using ht
  have he' : (faces r).all (H.contains ·) = true ↔ F.contains r = true := by rw [he]
  simpa using he'

#print axioms shadow
#print axioms clique_family

end Induced
end PrivateReplacements.Sharp
