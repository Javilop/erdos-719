module

public import FourDirections
import all PrivateDirections

/-! All edge requests before payment. Only vertices with more than one requested direction need an orientation. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Four
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 4 F M} {P : Row α → Row α}


def RequestEdge (Y : Scene 4 F M) (u v : Row α) := TypeA Y u v ∨ Needed Y u v

def label (Y : Scene 4 F M) (u v : Row α) := if TypeA Y u v then Y.tip v else Y.lost u v

def neighbours (Y : Scene 4 F M) (u : Row α) :=
  (singles 4 F M).filter (RequestEdge Y u)

def wants (Y : Scene 4 F M) (u : Row α) := (neighbours Y u).image (label Y u)

def Tight (Y : Scene 4 F M) (u : Row α) := Large Y u ∧ 1 < #(wants Y u)

theorem RequestEdge.adj (e : RequestEdge Y u v) : Adj Y u v :=
  e.elim (fun a => a.1) (fun b => b.adj.1)

theorem RequestEdge.swap (e : RequestEdge Y u v) : RequestEdge Y v u :=
  e.imp TypeA.symm Needed.swap

theorem mem_neighbours : v ∈ neighbours Y u ↔ RequestEdge Y u v :=
  ⟨fun h => (mem_filter.mp h).2,fun e => mem_filter.mpr ⟨e.adj.right,e⟩⟩

theorem label_A (a : TypeA Y u v) : label Y u v = Y.tip v := ite_eq_left a

theorem label_B (b : Needed Y u v) : label Y u v = Y.lost u v :=
  ite_eq_right (fun a : TypeA Y u v => a.tips b.adj.2)

theorem RequestEdge.in_dirs (e : RequestEdge Y u v) : label Y u v ∈ dirs Y u := by
  rcases e with x | x
  · rw [label_A x];exact x.direction
  rw [label_B x];exact x.adj.direction

theorem RequestEdge.in_wants (e : RequestEdge Y u v) : label Y u v ∈ wants Y u :=
  mem_image_of_mem _ (mem_neighbours.mpr e)

theorem two_only (v w : Row α) (h : ∀ r, RequestEdge Y u r → r = v ∨ r = w) :
    #(neighbours Y u) ≤ 2 := by
  have g : neighbours Y u ⊆ {v,w} := by
    intro r hr
    rw [mem_insert,mem_singleton]
    exact h r (mem_neighbours.mp hr)
  have e := card_insert_le v ({w} : Finset (Row α))
  rw [card_singleton] at e
  exact (card_le_card g).trans e

theorem all_A (a : TypeA Y u w) (none : ¬∃ r, Needed Y u r) :
    #(neighbours Y u) ≤ 2 := by
  have i : ∀ v ∈ neighbours Y u, TypeA Y u v :=
    fun v hv => (mem_neighbours.mp hv).resolve_right (fun h => none ⟨v,h⟩)
  have j := card_erase_add_one a.1.in_base
  rw [Y.base_size a.1.left] at j
  refine le_trans ?_ (show #((Y.base u).erase (Y.lost u w)) ≤ 2 by omega)
  exact card_le_card_of_injOn Y.tip
    (fun v hv => mem_erase.mpr ⟨(i v hv).distinct a,(i v hv).in_base⟩)
    (fun v hv r hr => (i v hv).tip_inj (i r hr))

theorem mixed_exists (z : Tight Y u) (a : TypeA Y u w) (b : Needed Y u v) :
    ∃ r q, TypeA Y u r ∧ Needed Y u q ∧ Y.lost u q ≠ Y.tip r := by
  by_contra ng
  have same {r q} (x : TypeA Y u r) (y : Needed Y u q) : Y.lost u q = Y.tip r :=
    by_contra fun d => ng ⟨_,_,x,y,d⟩
  have sub : wants Y u ⊆ {Y.tip w} := by
    intro i hi
    obtain ⟨r,h,rfl⟩ := mem_image.mp hi
    apply mem_singleton.mpr
    rcases mem_neighbours.mp h with x | y
    · exact (label_A x).trans ((same x b).symm.trans (same a b))
    exact (label_B y).trans (same a y)
  have l := card_le_card sub
  rw [card_singleton] at l
  exact Nat.not_lt_of_le l z.2

theorem Tight.degree (z : Tight Y u) : #(neighbours Y u) ≤ 2 := by
  by_cases a : ∃ w, TypeA Y u w
  · obtain ⟨w,h⟩ := a
    by_cases b : ∃ v, Needed Y u v
    · obtain ⟨v,i⟩ := b
      obtain ⟨r,q,x,y,d⟩ := mixed_exists z h i
      obtain ⟨l,m,_⟩ := y.mixed x d
      exact two_only r q fun p e => e.imp (l p) (fun j => m p j.adj)
    exact all_A h b
  by_cases b : ∃ v, Needed Y u v
  · obtain ⟨v,i⟩ := b
    obtain ⟨q,m⟩ := i.bound a
    exact two_only v q fun p e => m p (e.resolve_left (fun h => a ⟨p,h⟩))
  exact two_only ∅ ∅ fun p e => False.elim
    (b ⟨p,e.resolve_left (fun h => a ⟨p,h⟩)⟩)

end PrivateCover.Full.Four
