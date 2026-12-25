module

public import Trios
import all PrivateDirections

/-! The matching of B contacts, and the remaining unpaired owners. -/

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

def edges (Y : Scene k F M) (t : Row α) (P : Row α → Row α) :=
  (owners k M t).powerset.filter fun e => ∃ D' : Duo Y t P, D'.edge = e

def paired (Y : Scene k F M) (t : Row α) (P : Row α → Row α) :=
  (edges Y t P).biUnion id

def lonely (Y : Scene k F M) (t : Row α) (P : Row α → Row α) :=
  owners k M t \ paired Y t P

theorem mem_edges : I ∈ edges Y t P ↔ ∃ D' : Duo Y t P, D'.edge = I := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨D',rfl⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr D'.edge_mem,D',rfl⟩

theorem Duo.member (E : Duo Y t P) : E.edge ∈ edges Y t P := mem_edges.mpr ⟨E,rfl⟩

theorem Pending.count (g : Pending Y t P) :
    0 < #(edges Y t P) ∧ #(lonely Y t P) + 2 * #(edges Y t P) ≤ k := by
  obtain ⟨u,v,x⟩ := g.exists
  have E : Duo Y t P := ⟨u,v,g,x⟩
  refine ⟨card_pos.mpr ⟨_,E.member⟩,?_⟩
  have f : paired Y t P ⊆ owners k M t := by
    intro i hi
    obtain ⟨l,a,b⟩ := mem_biUnion.mp hi
    obtain ⟨_,rfl⟩ := mem_edges.mp a
    exact Duo.edge_mem _ b
  have s := card_sdiff_add_card_eq_card f
  have y : #(paired Y t P) = 2 * #(edges Y t P) := by
    unfold paired
    rw [card_biUnion]
    · have h : ∀ i ∈ edges Y t P, #(id i) = 2 := by
        intro i l
        obtain ⟨z,rfl⟩ := mem_edges.mp l
        exact z.count
      rw [sum_congr rfl h,sum_const,Nat.mul_comm]
      rfl
    intro i hi j hj ne
    obtain ⟨a,rfl⟩ := mem_edges.mp hi
    obtain ⟨b,rfl⟩ := mem_edges.mp hj
    exact a.disjoint b ne
  have z : #(owners k M t) ≤ #t :=
    card_le_card_of_injOn (gone t)
      (fun _ a => (Y.frame.moveTarget g.target (mem_owners.mp a)).lost.1)
      (fun _ a _ b => Y.frame.holes g.target (mem_owners.mp a) (mem_owners.mp b))
  rw [←y,lonely,s]
  exact z.trans (Y.frame.target_size g.target).le

theorem mem_lonely (g : Pending Y t P) :
    u ∈ lonely Y t P ↔ Own k M t u ∧ ∀ v, ¬ Clash k M t P u v := by
  rw [lonely,mem_sdiff,mem_owners]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro l v x
    let D' : Duo Y t P := ⟨u,v,g,x⟩
    exact l (mem_biUnion.mpr ⟨D'.edge,D'.member,mem_insert_self _ _⟩)
  intro x l
  obtain ⟨_,a,b⟩ := mem_biUnion.mp l
  obtain ⟨D',rfl⟩ := mem_edges.mp a
  rcases mem_insert.mp b with rfl | e
  · exact x _ D'.clash
  rw [mem_singleton.mp e] at x
  exact x _ D'.clash.swap

theorem lonely_own (l : u ∈ lonely Y t P) : Own k M t u := mem_owners.mp (mem_sdiff.mp l).1

theorem Pending.alone (g : Pending Y t P) (l : u ∈ lonely Y t P) (x : Own k M t v)
    (n : u ≠ v) : Avoid k (P u) (P v) :=
  not_touch.mp fun z => (mem_lonely g |>.mp l).2 v ⟨lonely_own l,x,n,z⟩

theorem Duo.unpaired (E : Duo Y t P) (h : u ∈ lonely Y t P) : u ∉ E.edge :=
  fun l => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨_,E.member,l⟩)

theorem Duo.other_hole (E : Duo Y t P) (h : u ∈ lonely Y t P) : gone t u ∉ E.holes :=
  mt (E.no_hole (lonely_own h)).mp (E.unpaired h)

theorem Duo.other_pin (E : Duo Y t P) (h : u ∈ lonely Y t P) : gone u t ∉ E.pins :=
  mt (E.no_pin (lonely_own h)).mp (E.unpaired h)

theorem Duo.other_safe (E : Duo Y t P) (h : u ∈ lonely Y t P) :
    Avoid k (P u) (Y.P E.right) := by
  rw [←E.pending.chosen E.oj E.adj.1.right]
  exact E.pending.alone h E.oj (fun e => E.unpaired h (e.symm ▸ mem_insert_of_mem
    (mem_singleton_self E.right)))

theorem Pending.solo (g : Pending Y t P) (l : u ∈ lonely Y t P) :
    Pivot t u (P u) (gone t u) (gone u t) (gone u (P u)) (gone (P u) u) :=
  Y.frame.pivot g.target (lonely_own l) (g.picks _ (lonely_own l))

end PrivateCover.Full
