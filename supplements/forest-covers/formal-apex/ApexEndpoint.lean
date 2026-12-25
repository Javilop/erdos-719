module

public import ApexTrade

/-! Section 6.2. The two paths cannot share an endpoint, whatever the other identifications. -/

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


def Begins (G : Family α) (a b i : α) :=
  (∃ j k, Short G a b i j k) ∨ ∃ j k l w, Long G a b i j k l w

theorem Hard.ends_short (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Short (link F {x}) a b i j k) (g : Short (link F {y}) a b i l w) : False := by
  apply o.trade e d h.ends_offer g.swap.ends_offer
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  obtain ⟨gab,gai,gal,gaw,gbi,gbl,gbw,gil,giw,glw⟩ := g.order
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl <;> simp only [pair_ident] at n <;> grind only

theorem Hard.ends_diff (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Short (link F {x}) a b i j k) (g : Long (link F {y}) a b i l w v z) : False := by
  apply o.trade e d h.ends_offer (g.swap.ends_offer (.inl rfl))
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  obtain ⟨gab,gai,gal,gaw,gav,gaz,gbi,gbl,gbw,gbv,gbz,gil,giw,giv,giz,glw,glv,glz,gwv,gwz,gvz⟩ := g.order
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl <;> simp only [pair_ident] at n <;> grind only

theorem Hard.ends_long (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (h : Long (link F {x}) a b i j k l w) (g : Long (link F {y}) a b i c f v z) : False := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  obtain ⟨gab,gai,gac,gaf,gav,gaz,gbi,gbc,gbf,gbv,gbz,gic,gif,giv,giz,gcf,gcv,gcz,gfv,gfz,gvz⟩ := g.order
  by_cases r : ({j,k} : Row α) = {c,f}
  · apply o.trade e d (h.ends_offer (.inl rfl)) (g.swap.ends_offer (.inr rfl))
    apply disjoint_left.mpr
    intro t m n
    simp only [mem_insert,mem_singleton] at m n
    rcases m with rfl | rfl | rfl <;> simp only [pair_ident] at n r <;> grind only
  apply o.trade e d (h.ends_offer (.inl rfl)) (g.swap.ends_offer (.inl rfl))
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl | rfl <;> simp only [pair_ident] at n r <;> grind only

theorem Hard.no_common (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (p : Begins (link F {x}) a b i) (q : Begins (link F {y}) a b i) : False := by
  rcases p with ⟨j,k,h⟩ | ⟨j,k,l,w,h⟩ <;> rcases q with ⟨c,f,g⟩ | ⟨c,f,v,z,g⟩
  · exact o.ends_short e d h g
  · exact o.ends_diff e d h g
  · exact o.ends_diff (fun m => e (linked m)) d.symm g h
  exact o.ends_long e d h g

end Representatives.Positions.Forests.ApexProof
