/-
  One private step and face covers, Part A.
  Javi Lopez, with OpenAI Codex (GPT-6). Lean 4.34.1.

  Bit i represents point i of the seven-point example. The order of
  the rows is fixed as in the paper. We check both the global one-step
  condition at M and failure of the local two-step condition at every
  maximum packing. The computation is by kernel reduction.
-/
import Init
namespace OnePrivateStep

abbrev Row := BitVec 7
def touch (a b : Row) : Bool := (a &&& b).cpop ≥ 2#7
def avoids (a b : Row) := touch a b = false
def Pack (N : List Row) := N.Pairwise avoids

/-- All packings, represented as sublists in the fixed order. -/
def packings : List Row → List (List Row)
  | [] => [[]]
  | x :: xs =>
    let L := packings xs
    L ++ (L.filter (fun C => C.all fun y => !touch x y)).map (x :: ·)

theorem complete {N F : List Row} (h : N.Sublist F) (hp : Pack N) :
    N ∈ packings F := by
  induction h with
  | slnil => simp [packings]
  | cons a _ ih => rw [packings]; exact List.mem_append_left _ (ih hp)
  | cons_cons a _ ih =>
    obtain ⟨avoid,tail⟩ := List.pairwise_cons.mp hp
    rw [packings]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨ih tail,?_⟩,rfl⟩)
    exact List.all_eq_true.mpr (fun x hx => by simp [show touch a x = false from avoid x hx])

def F : List Row := [41,73,49,81,14,22,38,70,42,74,50,82,44,76,52,84]
def M : List Row := [42,82,76,52]
def replacements (H N : List Row) (x : Row) : List Row :=
  H.filter fun y => !(N.contains y) && touch x y &&
    (N.all fun z => z == x || !touch y z)
def positive (H N : List Row) : Bool :=
  N.all fun x => !(replacements H N x).isEmpty
def step (H N : List Row) (predicate : List Row → Bool) : Bool :=
  N.any fun x => (replacements H N x).any fun y => predicate (N.replace x y)
def emptyInTwo (H N : List Row) : Bool :=
  step H N fun A => !positive H A || step H A fun B => !positive H B
def testTriple (H I : List Row) : Bool :=
  match I with
  | [x,y,z] =>
    let adj (a b : Row) :=
        (replacements H I a).any fun u => (replacements H I b).any fun v => touch u v
    let xy := adj x y
    let yz := adj y z
    let zx := adj z x
    (I.any fun u => (replacements H I u).length == 1) &&
      ((xy && yz) || (yz && zx) || (zx && xy)) && emptyInTwo H I
  | _ => false
/-- Removing one position of a packing of size four leaves a triple.
    Filtering out rows touching that position forms the induced family. -/
def bad (N : List Row) : Bool :=
  !positive F N || N.any fun a => testTriple (F.filter fun x => !touch x a) (N.erase a)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem family : F.Nodup ∧ F.length = 16 ∧ F.all (fun r => r.cpop == 3#7) = true := by
  decide +kernel

theorem witness : M.Sublist F ∧ Pack M ∧ M.length = 4 ∧
    positive F M = true ∧ step F M (fun N => !positive F N) = false := by
  unfold Pack avoids
  decide +kernel

theorem maximum : (packings F).all (fun N => N.length ≤ 4) = true := by decide +kernel

theorem upper {N : List Row} (h : N.Sublist F) (hp : Pack N) : N.length ≤ 4 :=
  of_decide_eq_true (List.all_eq_true.mp maximum _ (complete h hp))

theorem count : ((packings F).filter (fun N => N.length == 4)).length = 50 := by
  decide +kernel

theorem tests : ((packings F).filter (fun N => N.length == 4)).all bad = true := by
  decide +kernel

theorem fails {N : List Row} (h : N.Sublist F) (hp : Pack N) (hn : N.length = 4) :
    bad N = true :=
  List.all_eq_true.mp tests _ (List.mem_filter.mpr ⟨complete h hp, by simp [hn]⟩)

#print axioms family
#print axioms witness
#print axioms upper
#print axioms count
#print axioms fails
end OnePrivateStep
