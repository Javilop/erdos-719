module

public import ThreeAssignment
import all PrivateDirections

/-! One further pair per single. A position whose default is duplicated at an inactive A endpoint redirects its own purchase to its unique pending edge. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Three
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 3 F M}

variable {act : Row α → Prop}

def normal (Y : Scene 3 F M) (act : Row α → Prop) (u : Row α) :=
  if act u then pay Y u else home Y u

def Saved (Y : Scene 3 F M) (act : Row α → Prop) (u : Row α) :=
  ∃ q, HasA Y q ∧ ¬act q ∧ home Y q = home Y u

def Redirect (Y : Scene 3 F M) (A : Finset (Row α)) (act : Row α → Prop) (u : Row α) :=
  ∃ v, (∃ t, Need Y A t u v) ∧ External Y A u ∧ External Y A v ∧ Saved Y act u

def purchase (Y : Scene 3 F M) (A : Finset (Row α)) (act : Row α → Prop) (u : Row α) : Row α :=
  if h : Redirect Y A act u then {Y.drop u,Y.drop h.choose} else normal Y act u

def ledger (Y : Scene 3 F M) (A : Finset (Row α)) (act : Row α → Prop) :=
  A ∪ (singles 3 F M).image (purchase Y A act)

theorem purchase_size (Y : Scene 3 F M) (A : Finset (Row α)) (act : Row α → Prop)
    (j : u ∈ singles 3 F M) : #(purchase Y A act u) = 2 := by
  unfold purchase
  split
  next h => exact pair_size h.choose_spec.1.choose_spec.edge.drops.symm
  unfold normal
  split
  · exact pay_cost Y j
  exact home_cost Y j

theorem Fixed.budget (L : Fixed Y A) (act : Row α → Prop) :
    Faces 3 (ledger Y A act) ∧ #(ledger Y A act) ≤ #M * 2 := by
  refine ⟨faces_union L.faces ?_,(card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans L.bound)⟩
  intro r s
  obtain ⟨u,i,rfl⟩ := mem_image.mp s
  rw [purchase_size _ _ _ i]

theorem present (Y : Scene 3 F M) (A : Finset (Row α)) (act : Row α → Prop)
    (j : u ∈ singles 3 F M) : purchase Y A act u ∈ ledger Y A act :=
  mem_union_right _ (mem_image_of_mem _ j)

theorem Saved.cover (z : Saved Y act u) (A : Finset (Row α)) : home Y u ∈ ledger Y A act := by
  obtain ⟨q,⟨v,g⟩,n,h⟩ := z
  have r : ¬Redirect Y A act q := fun b => b.choose_spec.2.1.1 ⟨v,g⟩
  have f := present Y A act g.1.left
  rwa [purchase,dite_eq_right r,normal,ite_eq_right n,h] at f

theorem Bond.saved (K : Bond Y A t u v w p a b d e l m f g)
    (x : Policy Y A act) : Saved Y act u ∨ Saved Y act v := by
  by_cases n : act p
  · exact .inr ⟨w,⟨_,K.pair.edge⟩,
      x.default _ _ K.pair.edge.symm (.inr K.turn.mark) n,K.turn.homes.symm⟩
  exact .inl ⟨p,⟨_,K.pair.edge.symm⟩,n,K.homes.symm⟩

theorem Need.redirect (z : Need Y A t u v) (L : Fixed Y A) (x : External Y A u)
    (y : External Y A v) (g : Saved Y act u) : Hits (ledger Y A act) t := by
  have r : Redirect Y A act u := ⟨v,⟨t,z⟩,x,y,g⟩
  have m := Three.present Y A act z.edge.1.left
  rw [purchase,dite_eq_left r,←z.exclusive L x y r.choose_spec.1.choose_spec] at m
  exact ⟨_,m,insert_subset z.turn.line.2.fresh.1 (singleton_subset_iff.mpr z.line.2.fresh.1)⟩

namespace Policy
variable (G : Policy Y A act)
include G

theorem first (i : u ∈ singles 3 F M) : normal Y act u ∈ ledger Y A act := by
  by_cases j : Redirect Y A act u
  · obtain ⟨_,_,x,_,s⟩ := j
    have e : ¬act u := fun h => (G.other _ x.1).mp h x.2
    rw [normal,ite_eq_right e]
    exact s.cover A
  have h := present Y A act i
  rwa [purchase,dite_eq_right j] at h

theorem yes (i : u ∈ singles 3 F M) (y : act u) : pay Y u ∈ ledger Y A act := by
  have h := G.first i
  rwa [normal,ite_eq_left y] at h

theorem no (i : u ∈ singles 3 F M) (n : ¬act u) : home Y u ∈ ledger Y A act := by
  have h := G.first i
  rwa [normal,ite_eq_right n] at h

theorem active (i : u ∈ singles 3 F M) : home Y u ∈ ledger Y A act ∨ pay Y u ∈ ledger Y A act :=
  (Classical.em (act u)).elim (fun h => .inr (G.yes i h)) (fun h => .inl (G.no i h))

end Policy

end PrivateCover.Full.Three
