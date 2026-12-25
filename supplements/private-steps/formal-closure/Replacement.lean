module

public import Obstacle
import all PrivateDirections

/-! A local exchange pays for its full support and avoids a fixed target. Compatible exchanges combine without assuming disjoint supports. -/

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

def Apart (k : ℕ) (A B : Finset (Row α)) :=
  ∀ u ∈ A, ∀ v ∈ B, Avoid k u v

structure Exchange (k : ℕ) (F M : Finset (Row α)) (t : Row α)
    (I A : Finset (Row α)) : Prop where
  sub : I ⊆ M
  cover : #I ≤ #A
  scope : ∀ u ∈ A, Scope k F M I u
  avoids : ∀ u ∈ A, Avoid k u t
  packed : Packing k A

theorem Apart.flip (g : Apart k A B) : Apart k B A :=
  fun _ x _ y => PrivateCover.flip (g _ y _ x)

theorem Exchange.add (x : Exchange k F M t I A) (y : Exchange k F M t J B)
    (h : Frame k F M) (g : Apart k A B) : Exchange k F M t (I ∪ J) (A ∪ B) := by
  have d : Disjoint A B := disjoint_left.mpr fun _ a b =>
    avoids_ne (h.size _ (x.scope _ a).1) (g _ a _ b) rfl
  refine ⟨union_subset x.sub y.sub,?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint d]
    exact (card_union_le _ _).trans (Nat.add_le_add x.cover y.cover)
  · exact fun _ z => (mem_union.mp z).elim (fun e => (x.scope _ e).mono subset_union_left)
      (fun e => (y.scope _ e).mono subset_union_right)
  · exact fun _ z => (mem_union.mp z).elim (x.avoids _) (y.avoids _)
  intro u hu v hv n
  rcases mem_union.mp hu with a | a <;> rcases mem_union.mp hv with b | b
  · exact x.packed _ a _ b n
  · exact g _ a _ b
  · exact g.flip _ a _ b
  exact y.packed _ a _ b n

theorem Exchange.forbidden (x : Exchange k F M t I A) (h : Frame k F M)
    (ht : Target F M t) (f : owners k M t ⊆ I) : False := by
  have n : t ∉ A := fun e => avoids_ne (h.target_size ht) (x.avoids _ e) rfl
  have s : Scope k F M I t := ⟨ht.1,fun _ e p => f (mem_owners.mpr ⟨e,p⟩)⟩
  have sub : insert t A ⊆ remaining k F (M \ I) :=
    insert_subset (scope_iff.mp s) (fun _ e => scope_iff.mp (x.scope _ e))
  have g : Packing k (insert t A) := by
    intro u hu v hv l
    rcases mem_insert.mp hu with rfl | a <;> rcases mem_insert.mp hv with rfl | b
    · exact False.elim (l rfl)
    · exact flip (x.avoids _ b)
    · exact x.avoids _ a
    exact x.packed _ a _ b l
  have j := maximum_remaining h.size h.sub h.pk h.mx x.sub _ sub g
  rw [card_insert_of_notMem n] at j
  have c := x.cover
  omega

theorem Exchange.bundled {β : Type*} [DecidableEq β] {V : Finset β}
    {units rows : β → Finset (Row α)}
    (h : Frame k F M) (e : ∀ i ∈ V, Exchange k F M t (units i) (rows i))
    (p : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Apart k (rows i) (rows j)) :
    Exchange k F M t (V.biUnion units) (V.biUnion rows) := by
  induction V using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨empty_subset _,le_rfl,by simp,by simp,by simp [Packing]⟩
  | @insert i V n ih =>
    have f := ih (fun _ a => e _ (mem_insert_of_mem a))
      (fun _ a _ b => p _ (mem_insert_of_mem a) _ (mem_insert_of_mem b))
    rw [biUnion_insert,biUnion_insert]
    apply (e i (mem_insert_self _ _)).add f h
    intro u hu v hv
    obtain ⟨j,hj,b⟩ := mem_biUnion.mp hv
    exact p i (mem_insert_self _ _) j (mem_insert_of_mem hj)
      (fun l => n (l.symm ▸ hj)) u hu v b

variable [Nonempty α] {Y : Scene k F M} {P : Row α → Row α}

theorem Pending.lone_exchange (g : Pending Y t P) :
    Exchange k F M t (lonely Y t P) ((lonely Y t P).image P) := by
  refine ⟨fun _ a => (lonely_own a).1,?_,?_,?_,?_⟩
  · rw [card_image_of_injOn]
    intro u hu v hv e
    have q := (g.picks _ (lonely_own hu)).1
    rw [e] at q
    exact private_neighbour q (lonely_own hv).1 (g.picks _ (lonely_own hv)).1
  · intro p hp
    obtain ⟨_,x,rfl⟩ := mem_image.mp hp
    exact private_scope (g.picks _ (lonely_own x)).1 x
  · intro p hp
    obtain ⟨_,x,rfl⟩ := mem_image.mp hp
    exact (g.picks _ (lonely_own x)).2
  intro p hp q hq n
  obtain ⟨u,x,rfl⟩ := mem_image.mp hp
  obtain ⟨v,y,rfl⟩ := mem_image.mp hq
  exact g.alone x (lonely_own y) (fun e => n (congrArg P e))

theorem Aux.exchange (g : Aux Y t P) (i : g.Pick r) :
    Exchange k F M t g.block (g.trio r) := by
  obtain ⟨a,b,c⟩ := g.triple i
  exact ⟨sub_triple g.neighbour.1.v_mem g.pair.oi.1 g.pair.oj.1,
    by have h := card_insert_le g.row g.pair.edge;rw [b];unfold Aux.block;rw [g.pair.count] at h;exact h,
    fun _ e => (c _ e).1,fun _ e => (c _ e).2,a⟩

theorem Aux.lone_apart (g : Aux Y t P) (o : g.Open) (s : g.Safe r) :
    Apart k ((lonely Y t P).image P) (g.trio r) := by
  intro p hp q hq
  obtain ⟨u,h,rfl⟩ := mem_image.mp hp
  simp only [Aux.trio,mem_insert,mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact g.pair.other_safe h
  · exact g.no_d o h
  exact s _ h

end PrivateCover.Full
