module

public import ThreeLedger
import all PrivateDirections

/-! The purchases cover every internal row, special request, A request and pending B request, so every row is paid. -/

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

namespace Policy
variable (G : Policy Y A act)
include G

theorem internal (i : u ∈ singles 3 F M) (x : Owed Y A u) : Hits (ledger Y A act) (inside Y u) := by
  by_cases n : act u
  swap
  · exact ⟨_,G.no i n,subset_insert _ _⟩
  have b : HasA Y u := by_contra (fun e => (G.other u e).mp n x)
  obtain ⟨v,h⟩ := b
  rw [inside_pair h]
  exact ⟨_,G.no h.1.right (G.default u v h (.inl x) n),subset_insert _ _⟩

theorem special (L : Fixed Y A) (s : Special 3 F M t u) (miss : ¬ Hits A t) :
    Hits (ledger Y A act) t := by
  obtain ⟨k'⟩ := s.ticket Y
  have g : NoA Y u := fun ⟨_,x⟩ => no_A k' x
  exact special_paid s (G.yes k'.single ((G.other _ g).mpr (special_free L s miss)))

theorem first_kind (z : Request 3 F M t u v true) : Hits (ledger Y A act) t := by
  have x := (z.formA Y).1
  rcases G.cover u v x with h | h
  · exact a_paid z (G.yes x.1.left h)
  exact a_paid z.swap (G.yes x.1.right h)

theorem second_kind (L : Fixed Y A) (z : Need Y A t u v) : Hits (ledger Y A act) t := by
  by_cases a' : act u
  · exact z.paid (G.yes z.edge.1.left a')
  by_cases b' : act v
  · exact z.turn.paid (G.yes z.edge.1.right b')
  have nonA {u} (h : ¬act u) (n : NoA Y u) : External Y A u :=
    ⟨n,by_contra (fun y => h ((G.other _ n).mpr y))⟩
  have r : NoA Y u := by
    intro g
    have d' : HasA Y v := by_contra (fun n => z.turn.no_A L (nonA b' n) g)
    exact (G.work _ _ ⟨⟨t,z⟩,g,d'⟩).elim a' b'
  have x := nonA a' r
  have y := nonA b' (z.no_A L x)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,K⟩ := z.bond L x y
  rcases K.saved G with e' | e'
  · exact z.redirect L x y e'
  exact z.turn.redirect L y x e'

theorem complete (L : Fixed Y A) (t : Row α) (ht : t ∈ F) : Hits (ledger Y A act) t := by
  have m : A ⊆ ledger Y A act := subset_union_left
  by_contra ng
  have miss : ¬ Hits A t := fun y => ng (hit_mono y m)
  have f : Target F M t := ⟨ht,fun j => miss (L.all j)⟩
  have stock : Provision 3 F M t := by
    refine ⟨?_,fun u i n => (L.paid _ (mem_rich.mpr ⟨i.1,n⟩)).supply _ f i miss⟩
    intro u i x
    have j := mem_singles.mpr ⟨i.1,x⟩
    refine ⟨_,(Y.good _ j).1,not_touch.mp (fun h => ng ?_)⟩
    exact pay_cover j f i (m (L.base _ j)) (G.active j) (fun e' => by
      have o : Owed Y A u := by rw [Owed,e'];exact ⟨ht,miss⟩
      exact e' ▸ G.internal j o) h
  by_cases s : ∃ v, Special 3 F M t v
  · exact ng (G.special L s.choose_spec miss)
  by_cases a' : ∃ u v, Request 3 F M t u v true
  · obtain ⟨_,_,y⟩ := a'
    exact ng (G.first_kind y)
  have i : Running 3 F M t := ⟨Y.frame,f,stock,s⟩
  obtain ⟨P,g⟩ := i.choose Y a'
  obtain ⟨u,v,c⟩ := g.exists
  exact ng (G.second_kind L (u := u) (v := v) ⟨miss,P,g,c⟩)

end Policy

theorem cover (Y : Scene 3 F M) : Covered 3 F M := by
  obtain ⟨A,L⟩ := fixed_exists Y
  obtain ⟨act,G⟩ := assignment Y A
  obtain ⟨x,y⟩ := L.budget act
  exact ⟨_,x,y,G.complete L⟩

end PrivateCover.Full.Three
