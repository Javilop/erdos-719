/-
A density bound for arbitrary families of triples
Javi Lopez with OpenAI Codex (GPT-6). Lean 4.34.1 + Std.
Check the four displayed three-centre witnesses directly in the kernel.
Rows are lists of points and the exterior vertices are numbered as in the
manuscript, using 10 for the letter a.
-/
import Std
namespace SparseShadows
namespace Witness

abbrev Points := List Nat
abbrev Rows := List Points

def pairs : Points → Rows
  | [] => []
  | v :: tail => tail.map (fun w => [v,w]) ++ pairs tail

def contains (t e : Points) : Bool := e.all (fun i => t.contains i)


def clear : Rows → Bool
  | [] => true
  | p :: ps => (ps.all fun q => !(pairs p).any (contains q)) && clear ps

def around (i : Nat) (N R : Points) : Rows :=
  N.flatMap fun p => R.map (fun q => [i,p,q])

def allAround (i : Nat) (N R : Points) (allowRR : Bool) : Rows :=
  ((pairs (N ++ R)).filter (fun e => allowRR || !(contains R e))).map (i :: ·)

def test (N₁ N₂ R₁ R₂ : Points) (forbid knownMissing : Rows) (allowRR : Bool)
    (P C : Rows) : Bool :=
  let K := [1,2,3,4,5]
  let base := (pairs K).map (0 :: ·)
  let forced := (base.filter fun t => !forbid.any (contains t)) ++
    around 1 N₁ R₁ ++ around 2 N₂ R₂
  let possible := (base.filter fun t => !knownMissing.any (contains t)) ++ allAround 1 N₁ R₁ allowRR ++ allAround 2 N₂ R₂ allowRR
  let used := (P.flatMap pairs).eraseDups
  !P.isEmpty && C.length ≤ 2 * P.length && clear P &&
    P.all (fun p => p.length == 3 && p.eraseDups.length == 3 && forced.any (contains p)) &&
    C.all (fun e => e.length == 2 && e.eraseDups.length == 2) &&
    used.all (fun e => e.any (· ≤ 2) || C.any (contains e)) &&
    possible.all (fun t => !(used.any (contains t)) || C.any (contains t))

set_option maxHeartbeats 1000000

theorem caseA : test [2,3,4,5] [1,3,4,5] [6,7] [6,7] [[1,3],[3,5]] [] false
    [[0,1,2],[0,3,4],[1,4,6],[1,5,7],[2,3,7],[2,5,6]]
    [[0,1],[0,5],[1,5],[1,6],[1,7],[2,3],[2,4],[3,4],[3,7],[4,6],[5,6],[5,7]]
    = true := by decide +kernel

theorem caseB : test [2,3,4,5] [1,3,4,5] [6,7] [6,7] [[1,2]] [[1,2]] false
    [[0,2,5],[0,3,4],[1,3,6],[1,5,7],[2,3,7],[2,4,6]]
    [[0,1],[0,2],[0,5],[1,2],[1,5],[2,5],[3,4],[3,6],[3,7],[4,6],[4,7],[5,7]]
    = true := by decide +kernel

theorem caseC : test [2,4,5] [1,3,5] [6,7,8] [6,7,8] [[1,3],[2,4]] [[1,3],[2,4]] true
    [[0,1,2],[0,3,4],[1,4,6],[1,5,8],[2,3,7],[2,5,6]]
    [[0,5],[1,2],[1,4],[1,7],[2,3],[2,7],[3,4],[3,7],[4,6],[5,6],[5,8],[6,8]]
    = true := by decide +kernel

def d (i j : Nat) := test [3,4,5] [3,4,5] [6,7,8] [8,i,j] [[1,2],[3,4]] [[1,2]] true
    [[0,2,4],[0,3,5],[1,3,7],[1,4,6],[1,5,8],[2,3,8],[2,5,i]]
    [[0,3],[0,5],[1,4],[1,6],[1,7],[2,j],[2,4],[2,i],[3,5],[3,7],[3,8],[4,6],[5,8],[5,i]]

theorem caseD :
    [d 9 10, d 9 6, d 9 7, d 6 10, d 7 10, d 6 7, d 7 6].all id = true := by
  decide +kernel

#print axioms caseA
#print axioms caseB
#print axioms caseC
#print axioms caseD
end Witness
end SparseShadows
