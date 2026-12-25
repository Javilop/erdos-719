module

public import CompletePool
import all PrivateDirections

/-! A legal action uses a true original private option and then either stays or makes a newly private change. -/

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

variable {T : Board} {C E G : Card} {L W V : List ℕ}

def triangle (T : Board) (x y z : Card) : Bool :=
  (decide (x ∈ T.cards) && decide (y ∈ T.cards) && decide (z ∈ T.cards)) &&
  (x.id != y.id && x.id != z.id && y.id != z.id) &&
  connected x y z && simple x y z

def steps (T : Board) (L : List ℕ) (x y z : Card) (p q : ℕ) : Bool :=
  (decide (p ∈ x.priv) && decide (q ∈ L)) &&
  (near q y.id && !(near q z.id) && !(near q p)) &&
  confined T q [x.id,y.id]

structure Three (k : ℕ) (F M : Finset (Row α)) (X : Chart α) (T : Board)
    (x y z : Card) : Prop where
  xmem : x ∈ T.cards
  ymem : y ∈ T.cards
  zmem : z ∈ T.cards
  xy : x.id ≠ y.id
  xz : x.id ≠ z.id
  yz : y.id ≠ z.id
  test : Trial k F M (X.val x.id) (X.val y.id) (X.val z.id)

def ids (x y z : Card) := [x.id,y.id,z.id]

def region (X : Chart α) (x y z : Card) : Finset (Row α) :=
  {X.val x.id,X.val y.id,X.val z.id}

theorem Base.triangle (h : Base k F M X T) (g : Finite.triangle T C E G = true) :
    Three k F M X T C E G := by
  simp only [Finite.triangle,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at g
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,⟨⟨d,e⟩,f⟩⟩,j⟩,l⟩ := g
  exact ⟨a,b,c,d,e,f,(h.rows _ a).trial (h.rows _ b) (h.rows _ c) h.frame d e f j l⟩

theorem Three.scope (r : Three k F M X T C E G) (x : Legal X i)
    (g : Scope k F M (region X C E G) (X.val i)) : Known k F M X T.positions i := by
  refine ⟨x,g.mono ?_⟩
  exact sub_triple (in_space (position_mem r.xmem)) (in_space (position_mem r.ymem))
    (in_space (position_mem r.zmem))

theorem Three.final (r : Three k F M X T C E G) (h : Base k F M X T) (l : Pool k F M X T L)
    (g : steps T L C E G i j = true) :
    Legal X i ∧ Legal X j ∧ Private k F M (X.val C.id) (X.val i) ∧
      Positive k (remaining k F (M \ region X C E G)) {X.val j,X.val i,X.val G.id} := by
  simp only [steps,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at g
  obtain ⟨⟨⟨p,q⟩,⟨⟨yq,zq⟩,pq⟩⟩,conf⟩ := g
  have x := h.rows _ r.xmem
  have y := h.rows _ r.ymem
  have z := h.rows _ r.zmem
  have xy : X.val C.id ≠ X.val E.id := mt (x.legal.inj y.legal).mp r.xy
  have xz : X.val C.id ≠ X.val G.id := mt (x.legal.inj z.legal).mp r.xz
  have yz : X.val E.id ≠ X.val G.id := mt (y.legal.inj z.legal).mp r.yz
  obtain ⟨a,b⟩ := x.options _ p
  have f := l _ q
  refine ⟨a,f.1,b,?_⟩
  by_cases e : X.val j = X.val E.id
  · rw [e,insert_comm]
    exact (r.test.first x.mem y.mem z.mem xy xz b).1
  have s := f.restrict h.frame conf
  rw [space_two] at s
  exact h.frame.second r.test x.mem y.mem z.mem xy xz yz b s
    (rev ((f.1.test (f.size h.frame) _).mp yq)) ((f.1.avoid (f.size h.frame) _).mp pq) e

def checkGain (T : Board) (x y z : Card) (target r s i : ℕ) :=
  (i != target && near i target) &&
  (!(near i r) && !(near i s)) &&
  confined T i (ids x y z)

theorem Three.gain (r : Three k F M X T C E G) (h : Base k F M X T)
    (_p : Legal X i) (x : X.val j ≠ X.val i) (y : X.val l ≠ X.val i)
    (f : Positive k (remaining k F (M \ region X C E G)) {X.val i,X.val j,X.val l}) :
    ∃ n ∈ candidates C E G, Known k F M X T.positions n ∧ checkGain T C E G i j l n = true := by
  obtain ⟨u,s,b,t,g⟩ := f (X.val i) (by simp)
  have a := scope_iff.mpr s
  obtain ⟨n,d,e⟩ := (h.rows _ r.xmem).all_rows (h.rows _ r.ymem)
    (h.rows _ r.zmem) h.frame r.xy r.xz r.yz a
  obtain rfl := e.2
  have k' := h.frame.size _ a.1
  have nq := (e.1.avoid k' j).mpr (g _ (by simp) x)
  have ns := (e.1.avoid k' l).mpr (g _ (by simp) y)
  have ne : n ≠ i := fun z => b (z.symm ▸ (by simp : X.val i ∈ ({X.val i,X.val j,X.val l} : Finset _)))
  have np := (e.1.test k' i).mpr (rev t)
  have g' : Known k F M X (ids C E G) n := by
    refine ⟨e.1,?_⟩
    rwa [ids,space_three]
  have z := g'.confined h (by
    intro m hm
    simp only [ids,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact position_mem r.xmem
    · exact position_mem r.ymem
    exact position_mem r.zmem)
  exact ⟨n,d,r.scope e.1 a,by simp [checkGain,nq,ns,ne,np,z]⟩

end PrivateCover.Full.Finite
