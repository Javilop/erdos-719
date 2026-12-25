module

public import FourReciprocal
import all PrivateDirections

/-! The mixed form forbids a hole and leaves room for at most three owners. -/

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

variable {E : Duo Y t P}


def Big (Y : Scene 4 F M) (t : Row α) (P : Row α → Row α) :=
  ∀ u v, Clash 4 M t P u v → Large Y u

structure Oblique (E : Duo Y t P) (w : Row α) : Prop where
  arm : TypeA Y E.left w
  diff : E.bL ≠ Y.tip w

theorem no_A_owner (a : TypeA Y E.left w) : ¬Own 4 M t w := by
  intro o
  have x : Clash 4 M t P E.left w :=
    ⟨E.oi,o,a.1.ne,by
      rw [E.pending.chosen E.oi a.1.left,E.pending.chosen o a.1.right]
      exact a.1.touch⟩
  exact a.tips (E.pending.named x).1.2

theorem no_hole (x : i ∈ Y.base E.left) (n : E.bL ≠ i)
    (s : Scope 4 F M I (replaceRow E.left i E.aL))
    (l : ∀ u ∈ I, Own 4 M t u → u ∈ E.edge) (o : Own 4 M t u) : gone t u ≠ i := by
  intro e
  obtain ⟨m,d⟩ := Y.base_mem.mp x
  have h := (E.one.mem.mp m).resolve_left n.symm
  have y := Y.frame.moveTarget E.pending.target o
  have z : Move t (replaceRow E.left i E.aL) i E.bL := by
    refine Move.of_mem h.1 E.one.fresh.2 ?_
    intro r
    rw [replaceRow,mem_insert,mem_erase,E.one.mem]
    have := E.one.lost.1
    have := E.one.fresh.2
    grind only
  have f := l _ (s.2 _ o.1 ((Move.close_iff (Y.frame.rep_size o.1) y z).mpr (.inl e))) o
  have r := (E.no_hole o).mpr f
  rw [e,Duo.holes,mem_insert,mem_singleton] at r
  exact r.elim h.2 (fun z => d (z.trans E.dropL.symm))

theorem Oblique.names (s : Oblique E w) : E.bL ≠ Y.lost E.left w ∧
    E.aL = Y.lost w E.left ∧
    (Seen 4 F M E.left w E.right (Y.lost E.left w) E.aL ∨
     Seen 4 F M E.left w E.right (Y.tip w) E.aL) := by
  have i := s.arm.diff_mixed E.adj (by rw [E.lostL];exact s.diff)
  rw [CaseThree,E.lostL,E.dropR] at i
  exact ⟨i.1,i.2.1,by rw [i.2.1];exact i.2.2⟩

theorem Oblique.limit (s : Oblique E w) : #(owners 4 M t) ≤ 3 := by
  have l : ∀ u ∈ ({E.left,w,E.right} : Finset (Row α)), Own 4 M t u → u ∈ E.edge := by
    intro u hu o
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact False.elim (no_A_owner s.arm o)
    exact mem_insert_of_mem (mem_singleton_self _)
  have bound {i : α} (x : i ∈ Y.base E.left) (n : E.bL ≠ i)
      (z : Seen 4 F M E.left w E.right i E.aL) : #(owners 4 M t) ≤ 3 := by
    have h := (E.one.mem.mp (Y.base_mem.mp x).1).resolve_left n.symm
    have j := card_erase_add_one h.1
    rw [E.size] at j
    refine le_trans ?_ (show #(t.erase i) ≤ 3 by omega)
    exact card_le_card_of_injOn (gone t)
      (fun _ a => mem_erase.mpr ⟨no_hole x n z l (mem_owners.mp a),
        (Y.frame.moveTarget E.pending.target (mem_owners.mp a)).lost.1⟩)
      (fun _ a _ b => Y.frame.holes E.pending.target (mem_owners.mp a) (mem_owners.mp b))
  exact s.names.2.2.elim (bound s.arm.1.in_base s.names.1) (bound s.arm.in_base s.diff)

theorem Oblique.scarce (s : Oblique E w) : #(lonely Y t P) ≤ 1 := by
  have sub : lonely Y t P ⊆ owners 4 M t \ E.edge :=
    fun _ e => mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,E.unpaired e⟩
  have f := card_le_card sub
  have g := card_sdiff_add_card_eq_card E.edge_mem
  rw [E.count] at g
  have := s.limit
  omega

theorem Oblique.one (s : Oblique E w) : #(edges Y t P) = 1 := by
  have e : edges Y t P = {E.edge} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨E.member,?_⟩
    intro e he
    obtain ⟨D,rfl⟩ := mem_edges.mp he
    by_contra ng
    have f := card_le_card (union_subset D.edge_mem E.edge_mem)
    rw [card_union_of_disjoint (D.disjoint E ng),E.count,D.count] at f
    have := s.limit
    omega
  rw [e,card_singleton]

theorem another (b : Large Y E.left) (none : ¬∃ w, Oblique E w) : HighB Y E.left := by
  refine lt_of_lt_of_le b (card_le_card ?_)
  intro i hi
  rcases b.edges (by decide) hi with ⟨w,z,rfl⟩ | x
  · have eq : E.bL = Y.tip w := by_contra fun ng => none ⟨w,z,ng⟩
    exact mem_bdirs.mpr ⟨_,E.adj,eq.symm.trans E.lostL.symm⟩
  exact mem_bdirs.mpr x

theorem sole (b : Big Y t P) (E : Duo Y t P) : Sole E := by
  have one : #(edges Y t P) = 1 := by
    by_cases h : ∃ (D : Duo Y t P) (w : Row α), Oblique D w
    · obtain ⟨_,_,s⟩ := h
      exact s.one
    apply fewer E.pending
    intro u v e
    let D : Duo Y t P := ⟨u,v,E.pending,e⟩
    exact another (E := D) (b u v e) (fun z => h ⟨D,z⟩)
  intro i hi
  exact card_le_one.mp one.le i hi _ E.member

theorem aux_exists (a : HighB Y E.left) : ∃ G : Aux Y t P, G.pair = E := by
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < #E.rival from E.rivals a)
  obtain ⟨d,x⟩ := mem_erase.mp m
  obtain ⟨w,b,rfl⟩ := mem_bdirs.mp x
  exact ⟨⟨E,w,b,d⟩,rfl⟩

theorem toll_positive (b : Big Y t P) (a : HighB Y E.left) : 0 < #E.toll := by
  obtain ⟨G,rfl⟩ := aux_exists a
  obtain ⟨u,j⟩ := G.blocked (sole b G.pair)
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨j.1,j.2.2.1⟩⟩

theorem unique_other (b : Big Y t P) (l : #E.toll ≤ 1) (x : TypeB Y E.left v)
    (y : TypeB Y E.left w) (i : Y.lost E.left v ≠ E.bL)
    (j : Y.lost E.left w ≠ E.bL) : v = w := by
  let G : Aux Y t P := ⟨E,v,x,i⟩
  let H : Aux Y t P := ⟨E,w,y,j⟩
  obtain ⟨u,p⟩ := G.blocked (sole b G.pair)
  obtain ⟨r,q⟩ := H.blocked (sole b H.pair)
  have f : u = r := card_le_one.mp l u (mem_filter.mpr ⟨p.1,p.2.2.1⟩)
    r (mem_filter.mpr ⟨q.1,q.2.2.1⟩)
  subst r
  exact x.drop_inj y (p.2.1.symm.trans q.2.1)

end PrivateCover.Full.Four
