module

public import ApexRuns

/-! Joining ordinary path intervals and adding edges at the exceptional vertices. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions.Forests.ApexProof
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F G D A B T J R Q M P E L U : Family α}
  {W X Y Z C H I K V S t u p q r s : Row α}
  {a b c d e f g h i j k l x y z v w a' b' c' x' y' : α} {m n : ℕ}

variable {v₀ : ℕ → α} {i₀ j₀ k₀ l₀ : ℕ}

variable {P₀ Q₀ : ℕ → Prop} {s₀ t₀ r₀ : ℕ}

theorem Located.join (h : Strip G a b n v₀) (p : Located G v₀ n J m P₀)
    (q : Located G v₀ n R k₀ Q₀) (k : ∀ i, P₀ i → Q₀ i → False) :
    Located G v₀ n (J ∪ R) (m+k₀) (fun i => P₀ i ∨ Q₀ i) := by
  refine ⟨p.rows.merge q.rows h.graph.size ?_,?_⟩
  · apply disjoint_left.mpr
    intro x g l
    obtain ⟨i,d,c,f⟩ := p.located _ g
    obtain ⟨j,r,s,w⟩ := q.located _ l
    have := h.path.inj i d j r (f.trans w.symm)
    exact k j (this ▸ c) s
  intro x m
  rw [ground_merge] at m
  rcases mem_union.mp m with l | l
  · obtain ⟨i,u,v,r⟩ := p.located _ l
    exact ⟨i,u,.inl v,r⟩
  obtain ⟨i,u,v,r⟩ := q.located _ l
  exact ⟨i,u,.inr v,r⟩

theorem Located.misses (h : Strip G a b n v₀) (p : Located G v₀ n J m P₀)
    (i : i₀ < n) (l : ¬P₀ i₀) : v₀ i₀ ∉ ground J := by
  intro x
  obtain ⟨j,d,c,e⟩ := p.located _ x
  exact l ((h.path.inj _ d _ i e) ▸ c)

theorem Located.not_first (h : Strip G a b n v₀) (p : Located G v₀ n J m P₀) :
    a ∉ ground J := by
  intro l
  obtain ⟨_,i,_,e⟩ := p.located _ l
  exact (h.avoid i).1 e

theorem Located.both (h : Strip G a b n v₀) (p : Located G v₀ n J m P₀)
    (e : Adj G a b) : Batch G (insert {a,b} J) (m+1) :=
  p.rows.more e (p.not_first h) (p.not_first h.swap)

theorem Located.single (h : Strip G a b n v₀) (p : Located G v₀ n J m P₀)
    (i : i₀ < n) (l : ¬P₀ i₀) (e : Adj G a (v₀ i₀)) :
    Batch G (insert {a,v₀ i₀} J) (m+1) :=
  p.rows.more e (p.not_first h) (p.misses h i l)

theorem Located.double (h : Strip G a b n v₀) (p : Located G v₀ n J m P₀)
    (i : i₀ < n) (j : j₀ < n) (k : i₀ ≠ j₀) (l : ¬P₀ i₀) (d : ¬P₀ j₀)
    (e : Adj G a (v₀ i₀)) (f : Adj G b (v₀ j₀)) :
    Batch G (insert {b,v₀ j₀} (insert {a,v₀ i₀} J)) (m+1+1) := by
  apply (p.single h i l e).more f
  · rw [ground_more]
    simp only [mem_union,mem_insert,mem_singleton,not_or]
    exact ⟨⟨h.diff.symm,(h.avoid i).2.symm⟩,p.not_first h.swap⟩
  rw [ground_more]
  simp only [mem_union,mem_insert,mem_singleton,not_or]
  exact ⟨⟨(h.avoid j).1,h.path.distinct j i k.symm⟩,p.misses h j d⟩

end Representatives.Positions.Forests.ApexProof
