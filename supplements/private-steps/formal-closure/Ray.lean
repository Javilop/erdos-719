module

public import Scene
import all PrivateDirections

/-! Two types of edges and their precise requests. The A direction is the other tip, the B direction is the missing base point. -/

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

def TypeA (Y : Scene k F M) (u v : Row α) :=
  Adj Y u v ∧ Y.drop v = Y.drop u

def TypeB (Y : Scene k F M) (u v : Row α) :=
  Adj Y u v ∧ Y.tip v = Y.tip u

theorem TypeA.symm (e : TypeA Y u v) : TypeA Y v u := ⟨e.1.swap,e.2.symm⟩

theorem TypeB.symm (e : TypeB Y u v) : TypeB Y v u := ⟨e.1.swap,e.2.symm⟩

theorem TypeA.tips (e : TypeA Y u v) : Y.tip v ≠ Y.tip u :=
  (e.1.two_shapes.resolve_left (fun g => g.2 e.2)).2

theorem TypeB.drops (e : TypeB Y u v) : Y.drop v ≠ Y.drop u :=
  (e.1.two_shapes.resolve_right (fun g => g.2 e.2)).2

theorem TypeA.in_base (e : TypeA Y u v) : Y.tip v ∈ Y.base u := by
  have x := Y.move e.1.left
  exact Y.base_mem.mpr ⟨x.reverse.keep e.1.tip_in e.tips,
    fun j => x.lost.2 (j ▸ e.1.tip_in)⟩

theorem TypeB.drop_out (e : TypeB Y u v) : Y.drop v ∉ u :=
  fun i => e.1.drop_out ((Y.move e.1.left).keep i e.drops)

theorem Adj.kind (e : Adj Y u v) : TypeA Y u v ∨ TypeB Y u v :=
  e.two_shapes.elim (fun h => .inr ⟨e,h.1⟩) (fun h => .inl ⟨e,h.1⟩)

theorem Adj.external (e : Adj Y u v) :
    Y.lost v u ∉ u ∧ Y.lost v u ≠ Y.tip u := ⟨e.pivot.beyond,e.pivot.be.symm⟩

theorem TypeA.roles (e : TypeA Y u v) :
    Finite.Roles u (Y.drop u) (Y.tip u) [Y.lost u v,Y.tip v] [Y.lost v u] := by
  refine ⟨by simp [e.1.diff.symm],by simp,?_,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact Y.base_mem.mp e.1.in_base
    exact Y.base_mem.mp e.in_base
  intro i hi
  rw [List.mem_singleton.mp hi]
  exact e.1.external

theorem TypeB.roles (e : TypeB Y u v) :
    Finite.Roles u (Y.drop u) (Y.tip u) [Y.lost u v] [Y.lost v u,Y.drop v] := by
  have d : Y.lost v u ≠ Y.drop v := fun f =>
    (Y.move e.1.right).lost.2 (f ▸ e.1.move.fresh.1)
  refine ⟨by simp,by simp [d],?_,?_⟩
  · intro i hi
    rw [List.mem_singleton.mp hi]
    exact Y.base_mem.mp e.1.in_base
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · exact e.1.external
  exact ⟨e.drop_out,fun j => e.1.drop_out (j.symm ▸ (Y.move e.1.left).fresh.1)⟩

theorem Request.swap {o : Bool} (r : Request k F M t u v o) : Request k F M t v u o := by
  obtain ⟨_,_,a,b,c⟩ := r
  exact ⟨_,_,a.rev,c,b⟩

theorem Request.named {o : Bool} (r : Request k F M t u v o) (Y : Scene k F M) :
    Adj Y u v ∧ Duel k F M t u (Y.P u) v (Y.P v) o := by
  obtain ⟨p,q,d,a,b⟩ := r
  have i := mem_singles.mpr ⟨d.left.1,a⟩
  have j := mem_singles.mpr ⟨d.right.1,b⟩
  obtain rfl := (Y.good _ i).2 p d.first.1
  obtain rfl := (Y.good _ j).2 q d.second.1
  exact ⟨⟨i,j,d.ne,(common (Y.frame.target_size d.target) d.left.2 d.right.2
    (Y.frame.pk _ d.left.1 _ d.right.1 d.ne)).1,d.touch⟩,d⟩

omit [Nonempty α] in
theorem Move.identify (m : Move u v a b) (x : i ∈ u) (y : i ∉ v) : i = a :=
  mem_singleton.mp (m.1 ▸ mem_sdiff.mpr ⟨x,y⟩)

theorem Request.formA (r : Request k F M t u v true) (Y : Scene k F M) :
    TypeA Y u v ∧ Move u t (Y.tip v) (Y.lost v u) := by
  obtain ⟨e,g⟩ := r.named Y
  have h := Y.frame.pivot g.target g.left g.first
  have j := Y.frame.pivot g.target g.right g.second
  have d : Y.drop u = Y.drop v := g.swap.2.2
  have q : gone t u ∈ Y.P v := (j.core h.stem.lost.1).mpr
    ⟨fun z => g.ne (Y.frame.holes g.target g.left g.right z),fun z => h.ad (z.trans d.symm)
    ⟩
  have b : gone u t = Y.tip v := g.swap.2.1.symm
  have a := e.move.reverse.identify q h.aout
  refine ⟨⟨e,d.symm⟩,?_⟩
  have z := h.stem.reverse
  rwa [b,a] at z

theorem Request.formB (r : Request k F M t u v false) (Y : Scene k F M) :
    TypeB Y u v ∧ Move u t (Y.lost u v) (Y.drop v) := by
  obtain ⟨e,g⟩ := r.named Y
  have h := Y.frame.pivot g.target g.left g.first
  have j := Y.frame.pivot g.target g.right g.second
  have d : Y.tip u = Y.tip v := g.swap.2.2
  have q : gone u t ∉ Y.P v := fun b => ((j.outside h.stem.fresh.2).mp b).elim
    (fun z => g.ne (Y.frame.pins g.target g.left g.right z))
    (fun z => h.be (z.trans d.symm))
  have b : gone t u = Y.drop v := g.swap.2.1.symm
  have a := e.move.identify h.bin q
  refine ⟨⟨e,d.symm⟩,?_⟩
  have z := h.stem.reverse
  rwa [b,a] at z

end PrivateCover.Full
