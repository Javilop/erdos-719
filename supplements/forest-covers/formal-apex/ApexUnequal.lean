module

public import ApexShared

/-! The short–long choice. The short matching avoids the triangle edge selected on the long side. -/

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


theorem Long.apart_fork (h : Long G a d x b k l w) (m : z ∈ ({a,b,d} : Row α))
    (p : z ≠ d) (q : i ∉ ({a,b,d} : Row α)) :
    Disjoint (fork {a,b,d} i z) ({{a,b},{k,l},{d,w}} : Family α) := by
  obtain ⟨ad,ax,ab,ak,al,aw,dx,db,dk,dl,dw,xb,xk,xl,xw,bk,bl,bw,kl,kw,lw⟩ := h.order
  have e : d ∈ ({a,b,d} : Row α).erase z := mem_erase.mpr ⟨p.symm,by simp⟩
  apply disjoint_left.mpr
  intro t u v
  rcases mem_insert.mp u with rfl | u
  · simp only [mem_insert,mem_singleton,pair_ident] at m q v
    grind only
  rw [←mem_singleton.mp u] at e
  have f : t ⊆ ({a,b,d} : Row α) := by rw [mem_singleton.mp u];exact erase_subset _ _
  rcases mem_insert.mp v with rfl | v
  · simp [ad.symm,db] at e
  rcases mem_insert.mp v with rfl | v
  · simp [dk,dl] at e
  rw [mem_singleton.mp v] at f
  have g : w ∈ ({a,b,d} : Row α) := f (by simp)
  simp [aw.symm,bw.symm,dw.symm] at g

theorem Hard.short_long (o : Hard F) (h : Short (link F {x}) a b y d i)
    (g : Long (link F {y}) a d x b k l w) : False := by
  obtain ⟨z,m,p,u⟩ := h.choose d
  obtain ⟨v,j,s⟩ := g.triad
  have t := g.apart_fork m p h.names.2.1
  apply o.dual (C := {i,d}) (H := {a,b,l}) h.ai.avoid_right u v Paid.empty
    (fork_avoids m h.names.1 h.ends) j t (by decide)
  · have := card_le_two (a := i) (b := d)
    have := card_le_three (a := a) (b := b) (c := l)
    omega
  · exact h.pays_mid (mem_union_left _ (mem_union_right _ (mem_insert_self _ _)))
  · exact s.more (subset_union_right.trans subset_union_left)
  intro z f
  rcases h.contacts o.size f with rfl | rfl | rfl <;> simp

end Representatives.Positions.Forests.ApexProof
