module

public import PositionBlocker

/-! The end insertion in Section 9. A bad interval in a maximum product forces a collision of the two outer rows or a witness across disjoint contacts. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

def Remote (S P : Parts α) (B : Family α) (i : Part α) (t : Row α) :=
  ∃ u ∈ B, i ∉ contacts S u ∧ Opposite P t u

theorem Blocker.no_remote (h : Blocker F S P B i t) (o : Product F S P)
    (d : B ⊆ both F S P) (r : ¬Remote S P B i t) :
    ∀ u ∈ B, ¬Compatible P t u := by
  intro u m q
  by_cases a : i ∈ contacts S u
  · exact h.2 u (mem_incident.mpr ⟨m,a⟩) q.symm
  exact r ⟨u,m,a,q.resolve_left (not_touch.mpr (lone_separate o h.1 (d m) a))⟩

theorem lone_add (h : t ∈ lone F S P i) (a : i ∈ vertices S B) :
    vertices S (insert t B) = vertices S B := by
  ext j
  simp only [mem_vertices,mem_insert]
  constructor
  · rintro ⟨u,rfl|m,k⟩
    · rw [(mem_lone.mp h).2,mem_singleton] at k
      exact mem_vertices.mp (k.symm ▸ a)
    exact ⟨_,m,k⟩
  exact fun ⟨u,m,k⟩ => ⟨u,.inr m,k⟩

theorem Interval.insert_ends (o : Product F S P) (p : Paths Reciprocal S)
    (h : Interval F S P B I) (a : i ∈ vertices S B) (b : j ∈ vertices S B)
    (r : Blocker F S P B i t) (s : Blocker F S P B j u)
    (k : #S + #P = packingNumber F) :
    Compatible P t u ∨ Remote S P B i t ∨ Remote S P B j u := by
  by_contra! ng
  obtain ⟨n,y,z⟩ := ng
  have v := (h.independent o p).add (mem_lone.mp s.1).1 (s.no_remote o h.rows z)
  have w := v.add (mem_lone.mp r.1).1 (by
    intro x m
    rcases mem_insert.mp m with rfl | m
    · exact n
    exact r.no_remote o h.rows y _ m)
  have c := w.bound o k
  have e := lone_add s.1 b
  rw [lone_add r.1 (by rw [e];exact a),e] at c
  have f : t ≠ u := fun q => n (.inl
    (by rw [q,Touch,inter_self,o.size _ (mem_lone.mp s.1).1.1];decide))
  have g : t ∉ insert u B := by
    intro m
    exact lone_out h.rows r.1 ((mem_insert.mp m).resolve_left f)
  rw [card_insert_of_notMem g,card_insert_of_notMem (lone_out h.rows s.1)] at c
  have l := (h.ends o p).2
  omega

theorem Bad.collision (o : Product F S P) (p : Paths Reciprocal S)
    (d : Bad F S P B) (n : #S + #P = packingNumber F) :
    ∃ i ∈ vertices S B, ∃ j ∈ vertices S B, i ≠ j ∧
      ∃ t u, Blocker F S P B i t ∧ Blocker F S P B j u ∧
        (Compatible P t u ∨ Remote S P B i t ∨ Remote S P B j u) := by
  obtain ⟨I,h,i,j,k,e,a,b⟩ := d.ends o p
  have v : i ∈ vertices S B \ I := by rw [e];simp
  have w : j ∈ vertices S B \ I := by rw [e];simp
  obtain ⟨t,r⟩ := h.blocker o p v a
  obtain ⟨u,s⟩ := h.blocker o p w b
  have x := (mem_sdiff.mp v).1
  have y := (mem_sdiff.mp w).1
  exact ⟨i,x,j,y,k,t,u,r,s,h.insert_ends o p x y r s n⟩

end Representatives.Positions
