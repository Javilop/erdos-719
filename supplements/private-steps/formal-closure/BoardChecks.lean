module

public import Board
import all PrivateDirections

/-! Validity checks for specified rows. Every check is a necessary consequence of the given diagram. -/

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

def consistent (c d : Card) : Bool :=
  if c.id == d.id then c.priv.all fun i => decide (i ∈ d.priv)
  else !(near c.id d.id) && c.priv.all fun i => !(near i d.id)

def confined (T : Board) (i : ℕ) (W : List ℕ) : Bool :=
  T.cards.all fun c => !(near i c.id) || decide (c.id ∈ W)

def admissible (T : Board) : Bool :=
  (T.cards.all fun c => T.cards.all (consistent c)) &&
  T.additional.all fun e => confined T e.id e.allowed

def supported (T : Board) : Bool :=
  T.additional.all fun e => e.allowed.all fun i => decide (i ∈ T.positions)

def linked (c d : Card) : Bool :=
  c.priv.any fun p => d.priv.any fun q => near p q

def connected (c d e : Card) : Bool :=
  let x := linked c d
  let y := linked c e
  let z := linked d e
  (x && y) || (x && z) || (y && z)

def simple (c d e : Card) : Bool :=
  c.priv.length == 1 || d.priv.length == 1 || e.priv.length == 1

theorem Correct.consistent (c : Correct k F M X C) (d : Correct k F M X E) (h : Frame k F M) :
    Finite.consistent C E = true := by
  by_cases z : C.id = E.id
  · simp only [Finite.consistent,z,beq_self_eq_true,ite_true,List.all_eq_true,decide_eq_true_eq]
    intro i hi
    have q := c.options i hi
    exact d.options_mem q.1 (z ▸ q.2)
  have e : X.val C.id ≠ X.val E.id := mt (c.legal.inj d.legal).mp z
  have p := (c.legal.avoid (c.size h) _).mpr (h.pk _ c.mem _ d.mem e)
  simp only [Finite.consistent,beq_iff_eq,z,ite_false,p,Bool.not_false,Bool.true_and,
    List.all_eq_true,Bool.not_eq_true']
  intro i hi
  obtain ⟨l,x⟩ := c.options i hi
  exact (l.avoid (h.private_size x) _).mpr (x.2.2.2 _ d.mem e.symm)

theorem Correct.linked (c : Correct k F M X C) (d : Correct k F M X E)
    (h : Frame k F M) (l : Finite.linked C E = true) :
    Link k F M (X.val C.id) (X.val E.id) := by
  simp only [Finite.linked,List.any_eq_true] at l
  obtain ⟨i,a,j,b,g⟩ := l
  obtain ⟨x,y⟩ := c.options _ a
  exact ⟨_,_,y,(d.options _ b).2,(x.test (h.private_size y) _).mp g⟩

theorem Known.confined (z : Known k F M X L i) (h : Base k F M X T)
    (s : ∀ j ∈ L, j ∈ T.positions) : Finite.confined T i L = true := by
  apply List.all_eq_true.mpr
  intro c hc
  by_cases e : near i c.id = true
  · have x := h.rows c hc
    obtain ⟨j,l,g⟩ := mem_space.mp (z.2.2 _ x.mem (rev ((z.1.test (z.size h.frame) _).mp e)))
    have y : Legal X j := by
      obtain ⟨d,a,rfl⟩ := List.mem_map.mp (s _ l)
      exact (h.rows _ a).legal
    have r := (y.inj x.legal).mp g
    simp [← r,l]
  simp [e]

theorem Known.restrict (x : Known k F M X T.positions i) (h : Frame k F M)
    (s : Finite.confined T i L = true) : Scope k F M (space X L) (X.val i) := by
  apply x.scope h
  intro c hc y
  have := List.all_eq_true.mp s c hc
  simpa [y] using this

theorem support_check (g : supported T = true) :
    ∀ e ∈ T.additional, ∀ i ∈ e.allowed, i ∈ T.positions := by
  simpa only [supported,List.all_eq_true,decide_eq_true_eq] using g

theorem Base.admissible (x : Base k F M X T) (g : supported T = true) :
    Finite.admissible T = true := by
  simp only [Finite.admissible,Bool.and_eq_true,List.all_eq_true]
  exact ⟨fun _ a _ b => (x.rows _ a).consistent (x.rows _ b) x.frame,
    fun _ e => (x.extra _ e).confined x (support_check g _ e)⟩

theorem Correct.trial (a : Correct k F M X C) (b : Correct k F M X E)
    (c : Correct k F M X G) (h : Frame k F M)
    (uv : C.id ≠ E.id) (uw : C.id ≠ G.id) (vw : E.id ≠ G.id)
    (con : connected C E G = true) (s : simple C E G = true) :
    Trial k F M (X.val C.id) (X.val E.id) (X.val G.id) := by
  have d := mt (a.legal.inj b.legal).mp uv
  have e := mt (a.legal.inj c.legal).mp uw
  have f := mt (b.legal.inj c.legal).mp vw
  have g : Sits k F M (X.val C.id) ∨ Sits k F M (X.val E.id) ∨
      Sits k F M (X.val G.id) := by
    simp only [simple,Bool.or_eq_true,beq_iff_eq] at s
    exact s.elim (fun l => l.elim (fun i => .inl (a.single i))
      (fun j => .inr (.inl (b.single j)))) fun l => .inr (.inr (c.single l))
  simp only [connected,Bool.or_eq_true,Bool.and_eq_true] at con
  rcases con with (⟨l,m⟩|⟨l,m⟩)|⟨l,m⟩
  · exact h.trial a.mem b.mem c.mem d e f (a.linked b h l) (a.linked c h m) g
  · exact (h.trial b.mem a.mem c.mem (Ne.symm d) f e (a.linked b h l).reverse
      (b.linked c h m) (by grind only)).symm
  exact (h.trial c.mem a.mem b.mem (Ne.symm e) (Ne.symm f) d (a.linked c h l).reverse
    (b.linked c h m).reverse (by grind only)).symm.swap

end PrivateCover.Full.Finite
