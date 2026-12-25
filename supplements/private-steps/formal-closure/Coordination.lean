module

public import CrossPair
import all PrivateDirections

/-! Nonreciprocal choices always work. In a reciprocal pair the top corners can be chosen to avoid the opposite direction. -/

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

namespace Raid
variable {L R : Raid Y t P}

theorem apart (n : L.edge ≠ R.edge) (z : Avoid k L.row R.row) : Apart k L.rows R.rows := by
  intro u hu v hv
  rcases L.aux.is_primary hu with x | rfl <;> rcases R.aux.is_primary hv with y | rfl
  · exact x.vs_primary y n
  · exact x.vs_pick R.pick n
  · exact flip (y.vs_pick L.pick n.symm)
  exact z

theorem coordinate (n : L.edge ≠ R.edge)
    (x : ∀ i, Strike L.aux L.row i → i ≠ R.aux.dir ∨ L.aux.dir ∉ R.aux.pair.holes)
    (y : ∀ i, Strike R.aux R.row i → i ≠ L.aux.dir ∨ R.aux.dir ∉ L.aux.pair.holes)
    (e : (R.aux.dir ∉ L.aux.pair.holes ∨ ¬Rim R.aux L.aux.pair.bL) ∨
      (L.aux.dir ∉ R.aux.pair.holes ∨ ¬Rim L.aux R.aux.pair.bL)) :
    Apart k L.rows R.rows := by
  apply apart n
  rcases L.aux.divide L.pick with ⟨_,l⟩ | ⟨_,a⟩ <;>
    rcases R.aux.divide R.pick with ⟨_,r⟩ | ⟨_,b⟩
  · rw [l,r]
    exact e.elim (Aux.vs_path n) (fun h => flip (Aux.vs_path n.symm h))
  · rw [l]
    exact flip (b.slice.vs_path n.symm (y _ b))
  · rw [r]
    exact a.slice.vs_path n (x _ a)
  exact a.slice.vs_slice b.slice n

theorem away (n : L.edge ≠ R.edge) (x : L.aux.dir ∉ R.aux.pair.holes) :
    Apart k L.rows R.rows :=
  coordinate n (fun _ _ => .inr x)
    (fun _ y => .inl (fun g => x (g ▸ y.slice.1))) (.inr (.inl x))

end Raid

namespace Aux
variable {G H' : Aux Y t P}

theorem mutual_safe (x : G.dir ∈ H'.pair.holes) (a : Strike G r i) : G.Safe r := by
  intro u l
  apply not_touch.mp
  intro e
  have b := (G.touches_corner l a.slice.2 a.slice.1 e).1
  exact H'.pair.other_hole l (b.symm ▸ x)

theorem precise (x : G.dir ∈ H'.pair.holes) (o : G.Open) (j : α) :
    ∃ r : Raid Y t P, r.aux = G ∧ ∀ i, Strike r.aux r.row i → i ≠ j := by
  by_cases e : G.spur = G.pair.bR
  · by_cases d : G.pair.aL = j
    · have l : Strike G G.rowJ G.pair.aR := ⟨e,.inr ⟨rfl,rfl⟩⟩
      refine ⟨⟨G,_,o,.inr ⟨e,.inr rfl⟩,mutual_safe x l⟩,rfl,?_⟩
      intro i b h
      have g := b.slice.2.holes
      change t \ G.rowJ = {G.dir,i} at g
      rw [G.shapeJ.holes] at g
      have y : G.pair.aL ∈ ({G.dir,G.pair.aR} : Row α) :=
        by rw [g,d,h];simp
      exact (mem_insert.mp y).elim (fun k => G.dir_ok.2 (k ▸ G.pair.aL_mem))
        (fun k => G.pair.a_ne (mem_singleton.mp k))
    have l : Strike G G.rowC G.pair.aL := ⟨e,.inl ⟨rfl,rfl⟩⟩
    refine ⟨⟨G,_,o,.inr ⟨e,.inl rfl⟩,mutual_safe x l⟩,rfl,?_⟩
    intro i b h
    have g := b.slice.2.holes
    change t \ G.rowC = {G.dir,i} at g
    rw [G.shapeC.holes] at g
    have y : G.pair.aL ∈ ({G.dir,i} : Row α) := by rw [←g];simp
    exact (mem_insert.mp y).elim (fun k => G.dir_ok.2 (k ▸ G.pair.aL_mem))
      (fun k => d ((mem_singleton.mp k).trans h))
  exact ⟨⟨G,_,o,.inl ⟨e,rfl⟩,fun _ l => G.peer_safe l⟩,rfl,fun _ b => False.elim (e b.1)⟩

theorem free_raid (g : Aux Y t P) (o : g.Open) : ∃ r : Raid Y t P, r.aux = g := by
  obtain ⟨r,i,j⟩ := g.choose
  exact ⟨⟨g,r,o,i,j⟩,rfl⟩

theorem pair_up (x : G.Open) (y : H'.Open)
    (n : G.pair.edge ≠ H'.pair.edge)
    (m : G.dir ∈ H'.pair.holes → H'.dir ∈ G.pair.holes → ¬Rim H' G.pair.bL) :
    ∃ L R : Raid Y t P, L.aux = G ∧ R.aux = H' ∧ Apart k L.rows R.rows := by
  by_cases a : G.dir ∈ H'.pair.holes
  swap
  · obtain ⟨l,i⟩ := G.free_raid x
    obtain ⟨r,j⟩ := H'.free_raid y
    refine ⟨l,r,i,j,Raid.away ?_ ?_⟩
    · rwa [Raid.edge,Raid.edge,i,j]
    rwa [i,j]
  by_cases b : H'.dir ∈ G.pair.holes
  swap
  · obtain ⟨l,i⟩ := G.free_raid x
    obtain ⟨r,j⟩ := H'.free_raid y
    refine ⟨l,r,i,j,Apart.flip (Raid.away ?_ ?_)⟩
    · rw [Raid.edge,Raid.edge,i,j];exact n.symm
    rwa [i,j]
  obtain ⟨l,i,u⟩ := precise a x H'.dir
  obtain ⟨r,j,v⟩ := precise b y G.dir
  refine ⟨l,r,i,j,Raid.coordinate ?_ ?_ ?_ ?_⟩
  · rwa [Raid.edge,Raid.edge,i,j]
  · intro a h; rw [j];exact .inl (u _ h)
  · intro a h; rw [i];exact .inl (v _ h)
  rw [i,j]
  exact .inl (.inr (m a b))

end Aux

end PrivateCover.Full
