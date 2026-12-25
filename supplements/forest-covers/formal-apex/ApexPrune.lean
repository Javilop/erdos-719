module

public import ApexRoads

/-! Lemma 4 and the pruning step. No enumeration of pairwise identifications is needed. -/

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


theorem linked (m : y ∈ ground (link F {x})) : x ∈ ground (link F {y}) := by
  obtain ⟨t,i,j⟩ := mem_ground.mp m
  have n : x ≠ y := fun e => (mem_point_link.mp i).1 (e ▸ j)
  exact in_ground (erase_link (mem_point_link.mp i).2 (mem_insert_of_mem j))
    (mem_erase.mpr ⟨n,mem_insert_self _ _⟩)

theorem Seed.no_tip (p : Seed F a D) (e : Tip D x b) (f : Tip D y d)
    (u : y ≠ b) : y ∉ ground (link F {x}) := by
  intro m
  have v : x ≠ d := fun s => u (e.only _ (s.symm ▸ f.edge.flip))
  rcases p.start e f u m with ⟨i,h⟩ | ⟨i,j,k,h⟩ <;>
    rcases p.start f e v (linked m) with ⟨l,g⟩ | ⟨l,w,z,g⟩
  · exact p.hard.short_short h g
  · exact p.hard.short_long h g
  · exact p.hard.short_long g h
  exact p.hard.long_long h g

def branches (D : Family α) := (ground D).filter fun x => ¬∃ b, Tip D x b

theorem mem_branches : x ∈ branches D ↔ x ∈ ground D ∧ ¬∃ b, Tip D x b := mem_filter

theorem Seed.keep (p : Seed F a D) (e : Tip D x b) (i : y ∈ ground D)
    (n : b ≠ y) (m : y ∈ ground (link F {x})) : y ∈ branches D := by
  refine mem_branches.mpr ⟨i,?_⟩
  rintro ⟨d,u⟩
  exact p.no_tip e u n.symm m

theorem Seed.pruned (p : Seed F a D) : (induced D (branches D)).Nonempty := by
  obtain ⟨x,b,e⟩ := tip_of_forest p.forest p.nonempty
  rcases p.forms e with ⟨i,j,k,h⟩ | ⟨i,j,k,l,w,h⟩
  · have r := p.tiny e h
    obtain ⟨_,_,_,_,bi,bj,_,_,_,_⟩ := h.order
    exact ⟨_,(r.ij.restrict (p.keep e r.ij.left bi h.ij.left)
      (p.keep e r.ij.right bj h.ij.right)).2⟩
  have r := p.road e h
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  exact ⟨_,(r.ij.restrict (p.keep e r.ij.left bi h.ij.left)
    (p.keep e r.ij.right bj h.ij.right)).2⟩

def twigs (D : Family α) (y : α) := (ground D).filter (fun x => Tip D x y)

theorem mem_twigs : x ∈ twigs D y ↔ Tip D x y :=
  ⟨fun m => (mem_filter.mp m).2,fun e => mem_filter.mpr ⟨e.edge.left,e⟩⟩

theorem Tip.core (e : Tip (induced D (branches D)) y c) :
    y ∈ branches D ∧ c ∈ branches D :=
  ⟨induced_ground D _ e.edge.left,induced_ground D _ e.edge.right⟩

theorem Tip.classify (e : Tip (induced D (branches D)) y c)
    (m : Adj D y x) : x = c ∨ x ∈ twigs D y := by
  by_cases k : ∃ b, Tip D x b
  · obtain ⟨b,h⟩ := k
    exact .inr (mem_twigs.mpr ((h.only _ m.flip).symm ▸ h))
  exact .inl (e.only _ (m.restrict e.core.1 (mem_branches.mpr ⟨m.right,k⟩)))

theorem Tip.twigs_some (e : Tip (induced D (branches D)) y c) : (twigs D y).Nonempty := by
  by_contra v
  apply (mem_branches.mp e.core.1).2
  exact ⟨c,⟨e.edge.1,(mem_induced.mp e.edge.2).1⟩,
    fun _ m => (e.classify m).resolve_right (fun k => v ⟨_,k⟩)⟩

end Representatives.Positions.Forests.ApexProof
