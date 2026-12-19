/-
Forest covers of triples and four-sets
Javi Lopez with OpenAI Codex (GPT-6). Lean 4.34.1 + Std.

Local constructions in the path arguments. Rows list points in increasing order.
-/
import Std

namespace ForestCovers.Turns

abbrev Points := List Nat
abbrev Rows := List Points

def inside (s t : Points) := s.all t.contains
def meets (s t : Points) := s.any t.contains

def pairs : Points → Rows
  | [] => []
  | v :: tail => tail.map (fun w => [v,w]) ++ pairs tail

def shortBase : Rows := [[1,2], [2,3], [1,6], [1,7], [3,6], [3,7]]
def extras : Rows := [[2,6], [2,7], [6,7]]
def longPath : Rows :=
  [[1,2], [2,3], [3,4], [4,5], [1,6], [1,7],
   [2,6], [2,7], [4,6], [4,7], [5,6], [5,7]]

def receives (g m : Rows) (incoming : Points) (b : Points) : Bool :=
  m.all g.contains && !m.contains incoming &&
  (m.flatten.eraseDups.length == m.flatten.length) && b.length ≤ m.length &&
  g.all (fun e => !meets e m.flatten || m.contains e || e == incoming || meets e b)

/-- In a short turn take incoming 12, outgoing 23, and the extra edge 16.
    Coordinates 6 and 7 denote the apex and the parent. -/
theorem short :
    (([] :: extras).all (fun missing =>
      receives (shortBase ++ extras.erase missing) [[2,3],[1,6]] [1,2] [6,7])) = true := by
  decide +kernel

/-- Only one edge is selected at a long turn. -/
theorem long : receives longPath [[3,4]] [2,3] [4] = true := by
  decide +kernel

def atLeaf : Rows := longPath.map (0 :: ·)
def packed : Rows := [[1,2,6], [0,1,7], [0,2,3], [0,5,6]]
def paid : Rows := [[1,2], [1,6], [2,6], [1,7], [2,3], [5,6], [0,4], [0,7]]

def legal (p c : Rows) : Bool :=
  let used := p.flatMap pairs
  let rows := [1,2,6] :: atLeaf
  !p.isEmpty && p.all rows.contains && (used.eraseDups.length == used.length) &&
  c.length ≤ 2*p.length &&
  used.all (fun e => e.contains 0 || c.contains e) &&
  rows.all (fun r => !(pairs r).any used.contains || c.any (fun e => inside e r))

theorem endTriangle : legal packed paid = true := by
  decide +kernel

example : legal packed (paid.erase [0,4]) = false := by
  decide +kernel

example : receives longPath [[3,4]] [4,5] [4] = false := by
  decide +kernel

#print axioms short
#print axioms long
#print axioms endTriangle

end ForestCovers.Turns
