module

public import PositionPathInput

/-! Count the ends of an interval without numbering a path. On a path the two outer ends occur at distinct singles. -/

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

def vertices (S : Parts α) (B : Family α) := B.biUnion (contacts S)

def incident (S : Parts α) (B : Family α) (i : Part α) :=
  B.filter fun t => i ∈ contacts S t

theorem mem_vertices : i ∈ vertices S B ↔ ∃ t ∈ B, i ∈ contacts S t := mem_biUnion

theorem mem_incident : t ∈ incident S B i ↔ t ∈ B ∧ i ∈ contacts S t := mem_filter

theorem vertices_sub (S : Parts α) (B : Family α) : vertices S B ⊆ S := by
  intro i h
  obtain ⟨_,_,a⟩ := mem_vertices.mp h
  exact (mem_contacts.mp a).1

theorem vertex_pos (h : i ∈ vertices S B) : 1 ≤ #(incident S B i) := by
  obtain ⟨_,m,a⟩ := mem_vertices.mp h
  exact card_pos.mpr ⟨_,mem_incident.mpr ⟨m,a⟩⟩

theorem incident_bound (o : Product F S P) (d : B ⊆ both F S P) (m : i ∈ S) :
    #(incident S B i) ≤ 2 :=
  (card_le_card (filter_subset_filter _ d)).trans (both_limit o m)

theorem incident_count (d : B ⊆ both F S P) :
    (∑ i ∈ vertices S B, #(incident S B i)) = #B * 2 := by
  unfold incident
  rw [count_relation (vertices S B) B (fun i t => i ∈ contacts S t)]
  apply sum_const_nat
  intro t m
  have a : ((vertices S B).filter fun i => i ∈ contacts S t) = contacts S t := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨mem_vertices.mpr ⟨_,m,h⟩,h⟩⟩
  rw [a,(mem_both.mp (d m)).2]

theorem incident_degree (o : Product F S P) (d : B ⊆ both F S P) :
    #(incident S B i) ≤ #(neighbours Reciprocal (vertices S B) i) := by
  have v : ∀ t : {t // t ∈ incident S B i}, ∃ j ∈ vertices S B,
      Reciprocal i j ∧ t.val = i.1 ∪ j.1 := by
    intro t
    obtain ⟨a,b⟩ := mem_incident.mp t.property
    obtain ⟨p,h⟩ := mem_both.mp (d a)
    obtain ⟨j,l,n⟩ := exists_mem_ne (by rw [h];decide : 1 < #(contacts S t)) i
    exact ⟨j,mem_vertices.mpr ⟨_,a,l⟩,(p.exactly o b l n.symm).2⟩
  choose f k e using v
  rw [← (show #(incident S B i).attach = #(incident S B i) from card_attach)]
  exact card_le_card_of_injOn f (fun t _ => mem_neighbours.mpr ⟨k t,(e t).1⟩)
    (fun t _ u _ l => Subtype.ext (by rw [(e t).2,(e u).2,l]))

theorem path_vertices (o : Product F S P) (p : Paths Reciprocal S)
    (d : B ⊆ both F S P) (h : B.Nonempty) : #B < #(vertices S B) := by
  obtain ⟨t,m⟩ := h
  obtain ⟨i,a⟩ := card_pos.mp (by rw [(mem_both.mp (d m)).2];decide : 0 < #(contacts S t))
  obtain ⟨j,b,r⟩ := p.2 _ (vertices_sub S B) ⟨i,mem_vertices.mpr ⟨t,m,a⟩⟩
  have c := sum_lt_sum (g := fun _ => 2)
    (fun k l => incident_bound o d (vertices_sub S B l))
    ⟨j,b,lt_of_le_of_lt ((incident_degree o d).trans r) (by decide : 1 < 2)⟩
  rw [incident_count d,sum_const] at c
  change #B * 2 < #(vertices S B) * 2 at c
  omega

end Representatives.Positions
