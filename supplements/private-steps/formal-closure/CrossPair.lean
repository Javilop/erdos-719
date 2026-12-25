module

public import Availability
import all PrivateDirections

/-! Cross-pair distance checks. The two primary rows are always safe. Only auxiliary choices require coordination. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

variable [Nonempty α]

variable {Y : Scene k F M}

variable {P C : Row α → Row α}

def Primary (D' : Duo Y t P) (r : Row α) :=
  ∃ R : Row α, Shape t r D'.holes R ∧ #R = 2 ∧ ∃ i ∈ R, i ∈ D'.pins

def Slice (g : Aux Y t P) (r : Row α) (a : α) :=
  a ∈ g.pair.holes ∧ Shape t r {g.dir,a} g.pair.pins

def Rim (g : Aux Y t P) (a : α) :=
  a ∈ ({g.spur,g.pair.tip,g.pair.bL} : Row α)

def Strike (g : Aux Y t P) (r : Row α) (a : α) :=
  g.spur = g.pair.bR ∧
  ((r = g.rowC ∧ a = g.pair.aL) ∨ (r = g.rowJ ∧ a = g.pair.aR))

theorem Strike.slice {g : Aux Y t P} (d : Strike g r a) : Slice g r a := by
  rcases d with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · have s := g.shapeC
    rw [i,pair_comm g.pair.bR] at s
    exact ⟨g.pair.aL_mem,s⟩
  exact ⟨g.pair.aR_mem,g.shapeJ⟩

theorem Aux.divide (g : Aux Y t P) (a : g.Pick r) :
    (g.spur ≠ g.pair.bR ∧ r = Y.P g.row) ∨ ∃ i, Strike g r i := by
  rcases a with x | ⟨e,z|z⟩
  · exact .inl x
  · exact .inr ⟨_,e,.inl ⟨z,rfl⟩⟩
  exact .inr ⟨_,e,.inr ⟨z,rfl⟩⟩

theorem Aux.is_primary (g : Aux Y t P) (x : u ∈ g.trio r) : Primary g.pair u ∨ u = r := by
  simp only [Aux.trio,mem_insert,mem_singleton] at x
  rcases x with rfl | rfl | e
  · exact .inl ⟨_,g.pair.shapeR,g.pair.right_size,_,mem_insert_of_mem
      (mem_singleton_self _),g.pair.bR_mem⟩
  · exact .inl ⟨_,g.shapeD,g.b_size,_,mem_insert_of_mem (mem_singleton_self _),g.pair.bL_mem⟩
  exact .inr e

variable {E E' : Duo Y t P} {G G' : Aux Y t P}

theorem Duo.four (n : E.edge ≠ E'.edge) : #(E.holes ∪ E'.holes) = 4 := by
  rw [card_union_of_disjoint (E.hole_disjoint E' n),E.hole_size,E'.hole_size]

theorem Primary.vs_primary (x : Primary E u) (y : Primary E' v) (n : E.edge ≠ E'.edge) :
    Avoid k u v := by
  obtain ⟨_,a,s,_⟩ := x
  obtain ⟨_,b,_⟩ := y
  exact a.far b E.size (by rw [s,Duo.four n])

theorem Primary.vs_path (x : Primary E u) (n : E.edge ≠ G.pair.edge) :
    Avoid k u (Y.P G.row) := by
  obtain ⟨_,a,s,_⟩ := x
  have g : E.holes ∪ G.pair.holes ⊆ E.holes ∪ insert G.dir G.pair.holes :=
    union_subset_union (Subset.refl _) (subset_insert _ _)
  exact a.far G.shapeP E.size (by rw [s,←show 4 = 2 + 2 from rfl,←Duo.four n];exact card_le_card g)

theorem Primary.vs_slice (x : Primary E u) (y : Slice G v i) (n : E.edge ≠ G.pair.edge) :
    Avoid k u v := by
  obtain ⟨_,a,s,j,b,j'⟩ := x
  have l := disjoint_left.mp (E.pin_disjoint G.pair n) j'
  have r := disjoint_right.mp (E.hole_disjoint G.pair n) y.1
  exact a.separate y.2 E.size b l (by
    rw [s]
    exact union_plus E.hole_size (mem_insert_of_mem (mem_singleton_self _)) r)

theorem Primary.vs_pick (x : Primary E u) (y : G.Pick v) (n : E.edge ≠ G.pair.edge) :
    Avoid k u v := by
  rcases G.divide y with ⟨_,rfl⟩ | ⟨_,p⟩
  · exact x.vs_path n
  exact x.vs_slice p.slice n

theorem Slice.size (x : Slice G v i) : #({G.dir,i} : Row α) = 2 :=
  pair_size (fun e => G.dir_ok.2 (e.symm ▸ x.1))

theorem Slice.vs_slice (x : Slice G u i) (y : Slice G' v j) (n : G.pair.edge ≠ G'.pair.edge) :
    Avoid k u v := by
  apply (x.2.avoid_iff y.2 G.pair.size).mpr
  rw [disjoint_iff_inter_eq_empty.mp (G.pair.pin_disjoint G'.pair n),card_empty,zero_add]
  exact x.size.ge.trans (card_le_card subset_union_left)

theorem Slice.vs_path (x : Slice G u i) (n : G.pair.edge ≠ G'.pair.edge)
    (e : i ≠ G'.dir ∨ G.dir ∉ G'.pair.holes) : Avoid k u (Y.P G'.row) := by
  apply x.2.far G'.shapeP G.pair.size
  rw [G.pair.pin_size,union_comm]
  have r := disjoint_left.mp (G.pair.hole_disjoint G'.pair n) x.1
  by_cases a : i = G'.dir
  · have j := e.resolve_left (by simp [a])
    exact union_plus G'.count (mem_insert_self _ _)
      (fun z => (mem_insert.mp z).elim (fun h => G.dir_ok.2 ((h.trans a.symm).symm ▸ x.1)) j)
  exact union_plus G'.count (mem_insert_of_mem (mem_singleton_self _))
    (fun z => (mem_insert.mp z).elim a r)

theorem Aux.vs_path (n : G.pair.edge ≠ G'.pair.edge)
    (e : G'.dir ∉ G.pair.holes ∨ ¬ Rim G' G.pair.bL) :
    Avoid k (Y.P G.row) (Y.P G'.row) := by
  have f : G.pair.holes ∪ G'.pair.holes ⊆ insert G.dir G.pair.holes ∪
      insert G'.dir G'.pair.holes := union_subset_union (subset_insert _ _) (subset_insert _ _)
  have c := card_le_card f
  rw [Duo.four n] at c
  rcases e with e | e
  · apply G.shapeP.far G'.shapeP G.pair.size
    rw [G.p_size]
    have w : insert G'.dir (G.pair.holes ∪ G'.pair.holes) ⊆
        insert G.dir G.pair.holes ∪ insert G'.dir G'.pair.holes :=
      insert_subset (mem_union_right _ (mem_insert_self _ _)) f
    have d := card_le_card w
    rw [card_insert_of_notMem (by simp [e,G'.dir_ok.2]),Duo.four n] at d
    exact d
  exact G.shapeP.separate G'.shapeP G.pair.size (by simp : G.pair.bL ∈
    ({G.spur,G.pair.tip,G.pair.bL} : Row α)) e (by rw [G.p_size];exact c)

end PrivateCover.Full
