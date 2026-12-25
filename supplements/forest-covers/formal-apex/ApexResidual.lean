module

public import ApexSelected

/-! A connected forest larger than a single selected edge has a residual edge at one of its ends. -/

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


theorem residual_incident (p : Forest T) (w : ground T ⊆ V) (b : #T+1 = #V)
    (n : 2 < #V) (u : J ⊆ T) (h : Matching J) (e : ({j,k} : Row α) ∈ J) :
    ∃ t ∈ T \ J, j ∈ t ∨ k ∈ t := by
  by_contra v
  let L : Row α := {j,k}
  have l : L ∈ T := u e
  have g : L ⊆ V := (in_ground l).trans w
  have s := card_sdiff_add_card_eq_card g
  have o := p.1 _ l
  have a : ground (T.erase L) ⊆ V \ L := by
    intro x m
    obtain ⟨t,i,q⟩ := mem_ground.mp m
    have r := mem_erase.mp i
    refine mem_sdiff.mpr ⟨w (in_ground r.2 q),?_⟩
    intro k'
    by_cases f : t ∈ J
    · exact r.1 (h.equal f e q k')
    apply v
    refine ⟨_,mem_sdiff.mpr ⟨r.2,f⟩,?_⟩
    rcases mem_insert.mp k' with z | z
    · exact .inl (z ▸ q)
    exact .inr ((mem_singleton.mp z) ▸ q)
  have := forest_few (p.shrink (erase_subset _ _)) a (card_pos.mp (by omega))
  have := card_erase_add_one l
  omega

theorem Hub.large_free_c (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Extension (star F y) (ordinary (star F y) a c {x}) J R)
    (e : x ∉ ground (J ∪ R)) (r : c ∉ ground (J ∪ R))
    (n : 2 < #(ordinary (star F y) a c {x})) : False := by
  have g := h.selected_edge s p e
  have b := h.endpoint_cost s p e
  have q := p.single e
  obtain ⟨_,t,w⟩ := residual_incident h.ordinary_forest (induced_ground _ _)
    (h.tight_endpoint s p e) n q.inside p.left g
  rcases w with u | u
  · obtain ⟨B,m,f,l⟩ := h.recycle q t u
    exact h.hard.recycle_middle s m b (mem_union_left _ g) f r l
  obtain ⟨B,m,f,l⟩ := h.recycle q t u
  exact h.hard.recycle_last s m b (mem_union_left _ g) f r l

theorem Hub.forced_apex (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Extension (star F y) (ordinary (star F y) a c {x}) J R)
    (e : x ∉ ground (J ∪ R)) (u : Adj (star F x) a y) :
    a ∈ ground (J ∪ R) := by
  by_contra r
  exact h.hard.at_apex_edge s (h.normal (p.single e)) (h.endpoint_cost s p e)
    (mem_union_left _ (h.selected_edge s p e)) u r

end Representatives.Positions.Forests.ApexProof
