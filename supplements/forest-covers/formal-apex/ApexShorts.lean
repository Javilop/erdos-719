module

public import ApexNames

/-! Two short paths with nonadjacent centres on each other's paths. Use distinct triangle edges. -/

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


theorem Short.omit_first (h : Short G a b y d i) (o : Sets 2 G) :
    Services G y (({a,b,d} : Row α).powersetCard 2) {i} := by
  intro t m n
  rw [mem_powersetCard,o _ m]
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [insert_subset_iff,meet_pair] at n ⊢

theorem Short.names (h : Short G a b y d i) :
    y ∉ ({a,b,d} : Row α) ∧ i ∉ ({a,b,d} : Row α) ∧ #({a,b,d} : Row α) = 3 := by
  obtain ⟨ab,ay,ad,ai,by',bd,bi,yd,_,di⟩ := h.order
  exact ⟨by simp [ay.symm,by'.symm,yd],by simp [ai.symm,bi.symm,di.symm],
    card_triple_eq_three_iff.mpr ⟨ab,ad,bd⟩⟩

theorem Short.ends (h : Short G a b i j k) : i ≠ k := by
  obtain ⟨_,_,_,_,_,_,_,_,n,_⟩ := h.order
  exact n

theorem fork_bill (c : #K = 3) (m : z ∈ K) (l : w ∈ K) (d : z ≠ w)
    (n : x ≠ y) (i j : α) : ∃ E, Paid E 2 ∧ ({x,y} : Row α) ∈ E ∧
      K.powersetCard 2 ⊆ fork K i z ∪ fork K j w ∪ E := by
  let A : Family α := {K.erase z,K.erase w}
  let B := K.powersetCard 2
  have u : A ⊆ B := by
    refine insert_subset (mem_powersetCard.mpr ⟨erase_subset _ _,?_⟩)
      (singleton_subset_iff.mpr (mem_powersetCard.mpr ⟨erase_subset _ _,?_⟩))
    · have := card_erase_add_one m;omega
    have := card_erase_add_one l;omega
  have k : #A = 2 := card_pair_eq_two_iff.mpr (fun e => d ((erase_inj K m).mp e))
  have p := Paid.row c
  have b : Paid (B \ A) 1 := by
    have t := card_sdiff_add_card_eq_card u
    have r : #B ≤ 3 := p.cost
    exact ⟨edge_sets p.pairs sdiff_subset,by omega⟩
  refine ⟨_,(Paid.one n).join b,mem_union_left _ (mem_singleton_self _),?_⟩
  intro t h
  by_cases e : t ∈ A
  · rcases mem_insert.mp e with rfl | g
    · exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
    exact mem_union_left _ (mem_union_right _ (mem_insert_of_mem g))
  exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h,e⟩))

theorem Hard.short_short (o : Hard F) (h : Short (link F {x}) a b y d i)
    (g : Short (link F {y}) a d x b j) : False := by
  have eq : ({a,d,b} : Row α) = {a,b,d} := by rw [pair_comm d b]
  obtain ⟨p,q,c⟩ := h.names
  obtain ⟨v,u,_⟩ := g.names
  rw [eq] at v u
  obtain ⟨z,m,_,s⟩ := h.choose a
  obtain ⟨w,l,k,t⟩ := g.choose z
  rw [eq] at l t
  have d := h.ai.avoid_right
  obtain ⟨E,e,r,f⟩ := fork_bill c m l k.symm d i j
  have h' := h.omit_first (point_link_sets o.size x)
  have g' := g.omit_first (point_link_sets o.size y)
  rw [eq] at g'
  exact o.dual d s t e (fork_avoids m p h.ends)
    (fork_avoids l v g.ends)
    (fork_disjoint m l k.symm q u) (by decide)
    (by rw [card_singleton,card_singleton]) (h'.more f) (g'.more f)
    (fun _ _ => .inr (.inr r))

end Representatives.Positions.Forests.ApexProof
