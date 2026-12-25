module

public import RayCheck
import all PrivateDirections

/-! Instantiating the centre and each neighbouring arm of a diagram. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Finite
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g : α} {i j l m n o : ℕ}

variable {X : Chart α}

variable {L Q P R S U V W : List α} {Y Z : List ℕ}

variable [Nonempty α] {S' : Scene k F M}

structure Hub (Y : Scene k F M) (X : Chart α) (u : Row α) (i : ℕ) : Prop where
  mem : u ∈ singles k F M
  rep : Says X u i
  drop : Point X (Y.drop u) 1
  tip : Point X (Y.tip u) 2

theorem Placed.hub (a : Placed X u (S'.drop u) (S'.tip u) Q R U V Y Z)
    (b : u ∈ singles k F M) : Hub S' X u (mainMask Q.length Y) :=
  ⟨b,a.rep,a.drop,a.tip⟩

theorem Hub.private_row (h : Hub S' X u i) : Says X (S'.P u) (i ^^^ 1 ^^^ 2) :=
  h.rep.step (S'.move h.mem) h.drop h.tip

theorem Hub.central (h : Hub S' X u i) : Correct k F M X (centre i) :=
  h.rep.single h.private_row (mem_singles.mp h.mem).1 (S'.good _ h.mem)

theorem Hub.neighbour (h : Hub S' X u i) (x : Adj S' u v)
    (a : Point X (S'.lost u v) j) (b : Point X (S'.lost v u) l) :
    Says X (S'.P v) (priv i j l) :=
  h.private_row.step x.move a b

theorem Hub.row_A (h : Hub S' X u i) (x : TypeA S' u v)
    (a : Point X (S'.lost u v) j) (b : Point X (S'.tip v) m) (c : Point X (S'.lost v u) l) :
    Says X v (cardA i j m l).id :=
  (h.neighbour x.1 a c).step (S'.move x.1.right).reverse b (x.2.symm ▸ h.drop)

theorem Hub.row_B (h : Hub S' X u i) (x : TypeB S' u v)
    (a : Point X (S'.lost u v) j) (c : Point X (S'.lost v u) l) (d : Point X (S'.drop v) m) :
    Says X v (cardB i j l m).id :=
  (h.neighbour x.1 a c).step (S'.move x.1.right).reverse (x.2.symm ▸ h.tip) d

theorem Hub.named_A (h : Hub S' X u i) (x : TypeA S' u v)
    (a : Point X (S'.lost u v) j) (b : Point X (S'.tip v) m) (c : Point X (S'.lost v u) l) :
    Correct k F M X (cardA i j m l) :=
  (h.row_A x a b c).single (h.neighbour x.1 a c) x.1.v_mem (S'.good _ x.1.right)

theorem Hub.named_B (h : Hub S' X u i) (x : TypeB S' u v)
    (a : Point X (S'.lost u v) j) (c : Point X (S'.lost v u) l) (d : Point X (S'.drop v) m) :
    Correct k F M X (cardB i j l m) :=
  (h.row_B x a c d).single (h.neighbour x.1 a c) x.1.v_mem (S'.good _ x.1.right)

omit [Nonempty α] in
theorem board_three {C E G : Card} (h : Frame k F M) (x : Correct k F M X C)
    (y : Correct k F M X E) (z : Correct k F M X G) : Base k F M X ⟨[C,E,G],[]⟩ := by
  refine ⟨h,?_,fun _ e => False.elim (List.not_mem_nil e)⟩
  intro o ho
  change o ∈ [C,E,G] at ho
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl <;> assumption

omit [Nonempty α] in
theorem outcome_ne {T : Board} {L : List (List ℕ)} (b : Outcome k F M X T L) : L ≠ [] :=
  fun l => by obtain ⟨_,j,_⟩ := b;rw [l] at j;exact List.not_mem_nil j

omit [Nonempty α] in
theorem Says.recover {T : Board} (s : Says X t i) (l : Known k F M X T.positions i) :
    Scope k F M (space X T.positions) t := s.2 ▸ l.2

omit [Nonempty α] in
theorem space_exact {C E G : Card} (x : Says X u C.id) (y : Says X v E.id)
    (z : Says X w G.id) : space X (Board.positions ⟨[C,E,G],[]⟩) = {u,v,w} := by
  change space X [C.id,E.id,G.id] = _
  rw [space_three,x.2,y.2,z.2]

omit [Nonempty α] in
theorem named_change {T : Board} (x : Says X u i) (a' : Point X a j) (b' : Point X b l)
    (a0 : a ∈ u) (b0 : b ∉ u)
    (r : Known k F M X T.positions (i ^^^ j ^^^ l)) :
    Scope k F M (space X T.positions) (insert b (u.erase a)) :=
  (x.step (replace_move a0 b0) a' b').recover r

end PrivateCover.Full.Finite
