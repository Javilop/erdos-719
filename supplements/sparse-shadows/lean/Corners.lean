/-
A density bound for arbitrary families of triples
Javi Lopez with OpenAI Codex (GPT-6). Lean 4.34.1 + Std.

Direct checks of the two small matchings, the six-cycle choice,
and the normalized packings and cover on nine points.
-/
import Std
namespace SparseShadows.Corners

abbrev Points := List Nat
abbrev Rows := List Points

def inside (a b : Points) := a.all b.contains
def meets (a b : Points) := a.any b.contains

def pairs : Points → Rows
  | [] => []
  | v :: tail => tail.map (fun w => [v,w]) ++ pairs tail

def triples : Points → Rows
  | [] => []
  | v :: tail => (pairs tail).map (v :: ·) ++ triples tail

def distinct (a : Points) := a.eraseDups.length == a.length

def reduction (G M : Rows) (C : Points) : Bool :=
  !M.isEmpty && M.all G.contains && distinct M.flatten &&
  C.length ≤ M.length &&
  G.all (fun e => M.contains e || !meets e M.flatten || meets e C)

/-- The labels 0,1,2,3,4,5,6 correspond to a,b,c,p,q,r,s. -/
def base : Rows := [[0,1],[0,2],[1,3],[2,4],[3,5],[3,6],[4,5],[4,6]]
def square := base ++ [[1,5],[2,6]]

theorem subcubic :
    ([base ++ [[5,6]], base ++ [[5,6],[1,2]]].all
      (fun G => reduction G [[0,1],[5,6],[2,4]] [2,3,4])) &&
      reduction square [[0,1],[3,5],[4,6]] [2,3,5] = true := by
  decide +kernel

example : reduction square [[0,1],[2,4],[3,6]] [2,3,5] = false := by
  decide +kernel

/-- Two consecutive vertices on a six-cycle give two boundary edges.
    Each boundary edge should contain a marked vertex. -/
theorem sixCycle :
    (pairs (List.range 6)).all (fun marked =>
      (List.range 6).any (fun i =>
        meets marked [(i+5)%6,i] && meets marked [(i+1)%6,(i+2)%6])) = true := by
  decide +kernel

def S : Points := [1,2,3,4,5,6,7,8,9]
def cover := pairs [1,2,3,4,5] ++ pairs [6,7,8,9]

theorem balanced :
    (cover.length == 16 && (pairs [1,2,3,4,5]).all cover.contains &&
      (triples S).all (fun t => cover.any (fun e => inside e t))) = true := by
  decide +kernel

def disjoint : Rows → Bool
  | [] => true
  | t :: ts => ts.all (fun u => !(pairs t).any (fun e => inside e u)) && disjoint ts

/-- The centres x,x',y,y' are 6,9,7,8 respectively. Normalize
    J to 12,34 and the perfect matching P at y to 14,23. -/
def packing (K : Rows) : Rows :=
  [[6,1,2],[6,3,4],[7,1,4],[7,5,3],[8,4,5],[7,8,2]] ++ K.map (9 :: ·)

def test (K : Rows) : Bool :=
  let rows := packing K
  rows.length == 8 && disjoint rows &&
    rows.all (fun t => t.length == 3 && distinct t && inside t S && meets t [6,7,8,9])

theorem nine :
    [[[1,3],[2,4]], [[1,3],[2,5]], [[1,5],[2,3]]].all test = true := by
  decide +kernel

#print axioms subcubic
#print axioms sixCycle
#print axioms balanced
#print axioms nine
end SparseShadows.Corners
