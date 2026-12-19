import Std

/- Copyright (c) 2026 Javi Lopez. MIT license. With OpenAI Codex (GPT-6).
   The exceptional configuration, using a,b,c,d,A,B,C,D,z,x = 0,...,9.
   All checks in this file reduce in the Lean kernel. -/

namespace InducedBlocks.Exceptional

abbrev Row := List Nat
abbrev Family := List Row

def owners : Family :=
  [[1,2,3,4], [0,2,3,5], [0,1,3,6], [0,1,2,7]]

def support : Row := [0,1,4,5,8]

def options : Family :=
  [[1,2,4,5], [1,3,4,5], [0,2,4,5], [0,3,4,5],
   [0,1,6,9], [0,1,6,8], [0,1,7,9], [0,1,7,8]]

def solution : Family :=
  [[0,1,6,9], [0,1,7,8], [0,4,5,8], [0,2,3,4], [0,1,2,5], [1,3,4,5]]

def faces (q : Row) : Family := q.map fun i => q.erase i

def sub (p q : Row) : Bool := p.all q.contains

def initial : Family := [0,1,2,3] :: ((faces support) ++ owners ++ options)

def available (r : Row) : Bool :=
  (faces r).all fun f => initial.any (sub f)

def separated (r q : Row) : Bool := (r.filter q.contains).length ≤ 2

def packing : Family → Bool
  | [] => true
  | x :: xs => xs.all (separated x) && packing xs

def safe (t : Row) : Bool := !((support :: owners).any (sub t))

def contacts : List Family := solution.map fun q => (faces q).filter safe

def valid : Bool :=
  solution.length == 6 &&
  solution.all (fun r => r.eraseDups.length == 4 && r.length == 4 && available r) &&
  packing solution && contacts.all (fun t => t.length ≤ 3)

-- Enumerate one possible contact from each of three distinct rows.
def pairUnions : List Family → Family
  | [] => []
  | g :: gs =>
    (g.flatMap fun p => gs.flatMap fun h => h.map fun q => p ++ q) ++ pairUnions gs

def tripleUnions : List Family → Family
  | [] => []
  | g :: gs =>
    (g.flatMap fun p => (pairUnions gs).map fun q => p ++ q) ++ tripleUnions gs

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem solutionValid : valid := by decide +kernel

theorem unionsValid :
    (tripleUnions contacts).length = 74 ∧
    ((tripleUnions contacts).all fun u => 6 ≤ u.eraseDups.length) := by
  decide +kernel

#print axioms solutionValid
#print axioms unionsValid

end InducedBlocks.Exceptional
