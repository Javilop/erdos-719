module

public import ApexDiscount

/-! An endpoint c forces a connected ordinary path with a selected last edge and at most one outside match. -/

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


theorem Extension.one_free (p : Extension G V J R) (n : a ∉ V) (m : c ∉ V)
    (d : a ≠ c) (l : #R ≤ 1) : a ∉ ground (J ∪ R) ∨ c ∉ ground (J ∪ R) := by
  by_cases u : a ∈ ground (J ∪ R)
  swap
  · exact .inl u
  refine .inr (fun v => ?_)
  obtain ⟨i,f,r⟩ := p.partner n u
  obtain ⟨j,g,s⟩ := p.partner m v
  have t := pair_ident.mp (card_le_one.mp l _ r.2 _ s.2)
  exact t.elim (fun h => d h.1) (fun h => n (h.1 ▸ g))

theorem Hub.tight_endpoint (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Extension (star F y) (ordinary (star F y) a c {x}) J R)
    (e : x ∉ ground (J ∪ R)) :
    #(mainGraph (star F y) a c {x}) + 1 = #(ordinary (star F y) a c {x}) := by
  have t := forest_few h.ordinary_forest (induced_ground _ _)
    ⟨_,h.at_endpoint (mem_singleton_self _) s⟩
  have r := p.single e
  have u := p.balance
  by_contra v
  apply h.hard.basic_edge s (h.normal r) _ (subset_union_left.trans subset_union_left)
    (p.no_outside_pair (ordinary_first _ _ _ _) (ordinary_next _ _ _ _))
  rw [r.count]
  omega

theorem Hub.endpoint_line (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Extension (star F y) (ordinary (star F y) a c {x}) J R)
    (e : x ∉ ground (J ∪ R)) :
    Matching (mainGraph (star F y) a c {x} \ J) ∧ #R ≤ 1 := by
  have t := h.tight_endpoint s p e
  have u := p.balance
  have v := h.residual_matching s (p.single e)
    (p.no_outside_pair (ordinary_first _ _ _ _) (ordinary_next _ _ _ _)) (by omega)
  have f : #(mainGraph (star F y) a c {x} \ J) ≤ #J := p.maximum _ sdiff_subset v
  have l := card_sdiff_add_card_eq_card (p.single e).inside
  exact ⟨v,by omega⟩

theorem Hub.endpoint_cost (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Extension (star F y) (ordinary (star F y) a c {x}) J R)
    (e : x ∉ ground (J ∪ R)) :
    2 + #R + #(mainGraph (star F y) a c {x}) ≤ 2*#(J ∪ R) + 1 := by
  have := h.tight_endpoint s p e
  have := p.balance
  rw [(p.single e).count]
  omega

theorem Hub.selected_edge (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Extension (star F y) (ordinary (star F y) a c {x}) J R)
    (e : x ∉ ground (J ∪ R)) : ({j,k} : Row α) ∈ J := by
  have r := p.single e
  have b := h.endpoint_cost s p e
  have t := h.tight_endpoint s p e
  have m : j ∈ ground (star F y) := by
    by_contra n
    exact h.hard.hidden_edge s (h.normal r) b (subset_union_left.trans subset_union_left) n
      (p.one_free (ordinary_first _ _ _ _) (ordinary_next _ _ _ _) h.places.2.1
        (h.endpoint_line s p e).2)
  obtain ⟨_,_,aj,_,_,_,_,cj,_,_⟩ := s.order
  have u := mem_ordinary.mpr (show j ∈ ground (star F y) ∧ j ≠ a ∧ j ≠ c ∧
      j ∉ ({x} : Row α) from
    ⟨m,aj.symm,cj.symm,h.out (mem_singleton_self _) s.jk.left⟩)
  have g : ({j,k} : Row α) ∈ mainGraph (star F y) a c {x} := by
    by_contra w
    have := h.missing_margin (mem_singleton_self _) s u w
    omega
  by_contra q
  exact h.hard.saved_edge s (h.normal r) b (subset_union_left.trans subset_union_left)
    (p.no_outside_pair (ordinary_first _ _ _ _) (ordinary_next _ _ _ _))
    (fun w => q (r.in_ordinary g w)) (mem_union_right _ g)

theorem Hub.apex_active (h : Hub F a y c {x}) (s : Short (star F x) a y c j k)
    (p : Extension (star F y) (ordinary (star F y) a c {x}) J R)
    (e : x ∉ ground (J ∪ R)) : a ∈ ground (star F y) := by
  by_contra n
  have i := h.selected_edge s p e
  have l := h.endpoint_cost s p e
  exact h.hard.spent s (h.cheaper (p.single e) n) (by omega) (mem_union_left _ i)

end Representatives.Positions.Forests.ApexProof
