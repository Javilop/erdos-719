module

public import ApexMiddlePlans

/-! Section 5.1. Forbid a whenever xya is present, and c in the remaining case. -/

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


theorem Extension.partner (p : Extension G V J R) (n : x ∉ V) (m : x ∈ ground (J ∪ R)) :
    ∃ i ∈ V, Adj R x i := by
  rw [ground_merge] at m
  obtain ⟨_,j,k⟩ := mem_ground.mp ((mem_union.mp m).resolve_left (p.main_away n))
  obtain ⟨i,u,v,r,rfl⟩ := p.across _ j
  have g : x = v := mem_singleton.mp ((mem_insert.mp k).resolve_left fun e => n (e ▸ u))
  subst v
  exact ⟨i,u,(show Adj R i x from ⟨fun e => n (e ▸ u),j⟩).flip⟩

theorem Hub.prefer (h : Hub F a y c {x}) :
    ∃ J R, Extension (star F y) (ordinary (star F y) a c {x}) J R ∧
      Preferred (star F x) a y c (J ∪ R) := by
  by_cases f : Adj (star F x) a y
  · obtain ⟨J,R,u,v⟩ := h.extend (ordinary_first _ _ _ _)
    exact ⟨J,R,u,.inl ⟨f,v⟩⟩
  obtain ⟨J,R,u,v⟩ := h.extend (ordinary_next _ _ _ _)
  exact ⟨J,R,u,.inr ⟨f,v⟩⟩

theorem Hub.middle_partner (h : Hub F a y c {x}) (s : Short (star F x) a y i c k)
    (u : z ∈ ordinary (star F y) a c {x}) (v : Adj (star F y) x z) : z = i ∨ z = k := by
  obtain ⟨m,n,r,_⟩ := mem_ordinary.mp u
  have b : z ≠ y := fun e => point_link_away F y (e ▸ m)
  have f := s.points (v.shift h.hard.size).right
  grind only

theorem Hub.middle_case (h : Hub F a y c {x}) (s : Short (star F x) a y i c k) : False := by
  obtain ⟨J,R,u,v⟩ := h.prefer
  have l := h.middle_margin (mem_singleton_self _) s
  have b := u.balance
  by_cases z : x ∈ ground (J ∪ R)
  swap
  · have w := u.single z
    apply h.hard.middle_free s (h.normal w) _ v
    rw [w.count]
    omega
  have t := ordinary_missing (star F y) a c (mem_singleton_self x)
  obtain ⟨r,m,f⟩ := u.partner t z
  let L := R.erase ({x,r} : Row α)
  have d : x ∉ ground L := u.right.drop f.2 (mem_insert_self _ _)
  have w := u.central (erase_subset _ _) (disjoint_singleton_left.mpr d)
  have e : J ∪ L ⊆ J ∪ R := union_subset subset_union_left
    ((erase_subset _ _).trans subset_union_right)
  have p := v.more e
  have cost : 2 + #L + #(mainGraph (star F y) a c {x}) ≤ 2*#(J ∪ L)+1 := by
    have := card_erase_add_one f.2
    rw [w.count]
    unfold L
    omega
  have rfree : r ∉ ground (J ∪ L) := by
    rw [ground_merge]
    intro i
    rcases mem_union.mp i with j | j
    · obtain ⟨q,a,n⟩ := mem_ground.mp j
      have g := u.matching.equal (mem_union_left R a) (mem_union_right J f.2) n
        (mem_insert_of_mem (mem_singleton_self _))
      exact disjoint_left.mp u.apart a (g.symm ▸ f.2)
    exact u.right.drop f.2 (mem_insert_of_mem (mem_singleton_self _)) j
  have ac : ({a,c} : Row α) ∉ J ∪ L :=
    fun m => u.no_outside_pair (ordinary_first _ _ _ _) (ordinary_next _ _ _ _) (e m)
  have g : Adj (star F y) x r := ⟨f.1,u.extra f.2⟩
  rcases h.middle_partner s m g with rfl | rfl
  · exact h.hard.middle_used s (h.normal w) cost p (subset_union_left.trans subset_union_left) rfree ac
  exact h.hard.middle_used s.reverse (h.normal w) cost p (subset_union_left.trans subset_union_left) rfree ac

end Representatives.Positions.Forests.ApexProof
