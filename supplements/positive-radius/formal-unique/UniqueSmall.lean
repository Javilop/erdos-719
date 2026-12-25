module

public import UniqueCharts
import all PrivateDirections

/-! Every small component admits an invoice of one of the indicated kinds, independent of other components. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

open _root_.PrivateCover.Full.Finite

variable {X : Chart α} {T : Board} {L W V : List ℕ} {a₁ a₂ m₁ m₂ b₁ j₁ j₂ : ℕ}

variable {Y : Scene 4 F M} {D' : Sheet} {G H' : Pose} {j' : Slot} {i' : Entry α}

variable [Nonempty α]


theorem from_pairA (o : Opt F M) (x : TypeA Y u v) : HasDeal Y {u,v} := by
  obtain ⟨c,m,p,q⟩ := last_in_base x
  obtain ⟨X,h,a,b,_,l⟩ := coordinates x.1.left x.1.in_base x.in_base m
    x.1.diff.symm q.symm p.symm x.roles.right x.roles.outside
  have y : Point X (Y.lost v u) 32 := l.head
  have g := (h.rep.1.xor h.tip.legal).xor y.legal
  rw [show (29 ^^^ 2 ^^^ 32 : ℕ) = 63 from rfl] at g
  have z := h.row_A x a b y
  rw [show (cardA 29 4 8 32).id = 51 from rfl] at z
  have t : Base 4 F M X pairABoard := board_two Y.frame h.central (h.named_A x a b y)
  have f : space X [29,51] = {u,v} := by rw [space_two,h.rep.2,z.2]
  rw [←f]
  obtain ⟨D,i,r⟩ := sound o t pairAValid
  simp only [pairAGoals,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl
  · exact a_cycle_deal (centred h g t rfl r)
  exact a_grid_deal (centred h g t rfl r)

theorem from_pairB (o : Opt F M) (x : TypeB Y u v) : HasDeal Y {u,v} := by
  obtain ⟨b,i,c,j,p,q,r⟩ := remaining_two x.1.left x.1.in_base
  obtain ⟨X,h,a,_,_,l⟩ := coordinates x.1.left x.1.in_base i j
    p q r x.roles.right x.roles.outside
  have y : Point X (Y.lost v u) 32 := l.head
  have z : Point X (Y.drop v) 64 := l.next
  have g := ((h.rep.1.xor h.tip.legal).xor y.legal).xor z.legal
  rw [show (29 ^^^ 2 ^^^ 32 ^^^ 64 : ℕ) = 127 from rfl] at g
  have j' := h.row_B x a y z
  rw [show (cardB 29 4 32 64).id = 120 from rfl] at j'
  have t : Base 4 F M X pairBBoard := board_two Y.frame h.central (h.named_B x a y z)
  have f : space X [29,120] = {u,v} := by rw [space_two,h.rep.2,j'.2]
  rw [←f]
  obtain ⟨D,i,r⟩ := sound o t pairBValid
  simp only [pairBGoals,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl
  · exact b_cycle_deal (centred h g t rfl r)
  exact b_grid_deal (centred h g t rfl r)

theorem from_path (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w) : HasDeal Y {u,v,w} := by
  obtain ⟨c,m,p,q⟩ := last_in_base x
  obtain ⟨i,j⟩ := mixed o x y
  have n : Y.lost v u ≠ Y.lost w u := by
    rw [←j]
    exact (Y.base_mem.mp y.1.swap.in_base).2.symm
  have g : ∀ a ∈ [Y.lost v u,Y.lost w u], a ∉ u ∧ a ≠ Y.tip u := by
    intro a i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl | rfl
    · exact x.1.external
    exact y.1.external
  obtain ⟨X,h,a,b,_,l⟩ := coordinates x.1.left x.1.in_base x.in_base m
    x.1.diff.symm q.symm p.symm (by simp [n]) g
  have r : Point X (Y.lost v u) 32 := l.head
  have s : Point X (Y.lost w u) 64 := l.next
  have e : Point X (Y.lost u w) 8 := i.symm ▸ b
  have d : Point X (Y.drop w) 32 := j.symm ▸ r
  have g' := ((h.rep.1.xor h.tip.legal).xor r.legal).xor s.legal
  rw [show (29 ^^^ 2 ^^^ 32 ^^^ 64 : ℕ) = 127 from rfl] at g'
  have v' := h.row_A x a b r
  rw [show (cardA 29 4 8 32).id = 51 from rfl] at v'
  have w' := h.row_B y e s d
  rw [show (cardB 29 8 64 32).id = 116 from rfl] at w'
  have t : Base 4 F M X mixedBoard :=
    board_three Y.frame h.central (h.named_A x a b r) (h.named_B y e s d)
  have f : space X [29,51,116] = {u,v,w} := by rw [space_three,h.rep.2,v'.2,w'.2]
  rw [←f]
  obtain ⟨D,i,r⟩ := sound o t mixedValid
  rw [List.mem_singleton.mp i] at r
  exact path_deal (centred h g' t rfl r)

theorem from_triangle (o : Opt F M) (x : TypeA Y u v) (y : TypeA Y u w) (z : v ≠ w) :
    HasDeal Y {u,v,w} := by
  have i := same_loss x y z
  have n : Y.lost v u ≠ Y.lost w u := fun h => z (x.1.names_inj y.1 i h)
  have g : ∀ a ∈ [Y.lost v u,Y.lost w u], a ∉ u ∧ a ≠ Y.tip u := by
    intro a i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl | rfl
    · exact x.1.external
    exact y.1.external
  obtain ⟨p,_,q⟩ := x.separate y z
  obtain ⟨X,h,a,b,c,l⟩ := coordinates x.1.left x.1.in_base x.in_base y.in_base
    x.1.diff.symm q p (by simp [n]) g
  have r : Point X (Y.lost v u) 32 := l.head
  have s : Point X (Y.lost w u) 64 := l.next
  have e : Point X (Y.lost u w) 4 := i ▸ a
  have g' := ((h.rep.1.xor h.tip.legal).xor r.legal).xor s.legal
  rw [show (29 ^^^ 2 ^^^ 32 ^^^ 64 : ℕ) = 127 from rfl] at g'
  have v' := h.row_A x a b r
  rw [show (cardA 29 4 8 32).id = 51 from rfl] at v'
  have w' := h.row_A y e c s
  rw [show (cardA 29 4 16 64).id = 75 from rfl] at w'
  have t : Base 4 F M X threeABoard :=
    board_three Y.frame h.central (h.named_A x a b r) (h.named_A y e c s)
  have f : space X [29,51,75] = {u,v,w} := by rw [space_three,h.rep.2,v'.2,w'.2]
  rw [←f]
  obtain ⟨D,i,r⟩ := sound o t threeAValid
  rw [List.mem_singleton.mp i] at r
  exact a_triangle_deal (centred h g' t rfl r)

end PrivateCover.Full.Unique
