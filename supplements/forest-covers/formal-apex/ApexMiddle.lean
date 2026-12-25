module

public import ApexInternal

/-! Two short paths sharing an edge. Either exchange opposite spokes or pay the common edge and the exceptional pair. -/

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


theorem Short.spoke (h : Short G a b i j k) (v : Adj G a j) :
    Offer G {{a,j},{b,k}} {a,j} {b,i} {j,a} 2 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two v h.bk ⟨ab,ak,bj.symm,jk⟩,
    mem_insert_self _ _,card_le_two,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [meet_pair]

theorem Hard.spokes (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Short (link F {x}) a b i j k) (g : Short (link F {y}) a b j i l)
    (p : Adj (link F {x}) a j) (q : Adj (link F {y}) b i) : False := by
  apply o.trade e d (h.spoke p) (g.swap.spoke q)
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  obtain ⟨gab,gaj,gai,gal,gbj,gbi,gbl,gji,gjl,gil⟩ := g.order
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl <;> simp only [pair_ident] at n <;> grind only

theorem Hard.four_spokes (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Short (link F {x}) a b i j k) (g : Short (link F {y}) a b j i l)
    (p : Adj (link F {x}) b j) (q : Adj (link F {y}) b i) : False := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  have r := Batch.two h.ai p ⟨ab,aj,bi.symm,ij⟩
  have v := Batch.two g.ai q ⟨ab,ai,bj.symm,ij.symm⟩
  have u : Paid ({{i,j}} ∪ {{a,b}} : Family α) (2+2-(#({k} : Row α)+#({l} : Row α))) := by
    rw [card_singleton,card_singleton]
    exact (Paid.one ij).join (Paid.one ab)
  apply o.twins e d r v u _ (by decide) (by rw [card_singleton,card_singleton];decide)
  · intro t m _
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  · intro t m _
    rcases g.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair,pair_comm j i]
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl <;> simp only [pair_ident] at n <;> grind only

theorem Hard.shared_short (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Short (link F {x}) a b i j k) (g : Short (link F {y}) a b j i l) : False := by
  rcases h.left with p | ⟨_,p⟩ <;> rcases g.left with q | ⟨_,q⟩
  · exact o.four_spokes e d h.swap g.swap p q
  · exact o.spokes e d h g p q
  · exact o.spokes e d h.swap g.swap p q
  exact o.four_spokes e d h g p q

theorem Hard.short_edge (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Short (link F {x}) a b i j k) (g : Short (link F {y}) a b c f v)
    (p : ({i,j} : Row α) = {c,f}) : False := by
  rcases pair_ident.mp p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact o.no_common e d h.begins g.begins
  exact o.shared_short e d h g

theorem Hard.shorts_apart (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Short (link F {x}) a b i j k) (g : Short (link F {y}) a b c f v) :
    ({i,j} : Row α) ∉ inside (link F {y}) a b := by
  intro p
  rcases g.inner p with n | n
  · exact o.short_edge e d h g n
  exact o.short_edge e d h g.reverse (n.trans (pair_comm _ _))

end Representatives.Positions.Forests.ApexProof
