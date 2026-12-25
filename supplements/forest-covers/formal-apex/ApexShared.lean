module

public import ApexShorts

/-! Third points of mixed rows, and the common triad on the long side of Section 6.1. -/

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


theorem link_row_pair (o : Sets 3 F) (e : ({x,y,d} : Row α) ∈ F) :
    Adj (link F {x}) y d := by
  obtain ⟨a,b,c⟩ := card_triple_eq_three_iff.mp (o _ e)
  exact ⟨c,mem_point_link.mpr ⟨by simp [a,b],e⟩⟩

theorem Adj.row (h : Adj (link F {x}) a b) : ({x,a,b} : Row α) ∈ F :=
  (mem_point_link.mp h.2).2

theorem Long.contacts (h : Long (link F {x}) a b y d k l w) (o : Sets 3 F)
    (e : ({x,y,z} : Row α) ∈ F) : z = a ∨ z = b ∨ z = d := by
  obtain ⟨ab,ay,ad,ak,al,aw,by',bd,bk,bl,bw,yd,yk,yl,yw,dk,dl,dw,kl,kw,lw⟩ := h.order
  have p := h.edges _ (link_row_pair o e).2
  simp only [pair_ident] at p
  grind only

theorem Short.contacts (h : Short (link F {x}) a b y d k) (o : Sets 3 F)
    (e : ({x,y,z} : Row α) ∈ F) : z = a ∨ z = b ∨ z = d := by
  obtain ⟨ab,ay,ad,ak,by',bd,bk,yd,yk,dk⟩ := h.order
  have p := h.edges _ (link_row_pair o e).2
  simp only [pair_ident] at p
  grind only

theorem Long.triad (h : Long G a b y d k l w) :
    Batch G {{a,d},{k,l},{b,w}} 3 ∧ y ∉ ground ({{a,d},{k,l},{b,w}} : Family α) ∧
    Services G y {{a,d},{k,l},{b,w}} {a,d,l} := by
  obtain ⟨ab,ay,ad,ak,al,aw,by',bd,bk,bl,bw,yd,yk,yl,yw,dk,dl,dw,kl,kw,lw⟩ := h.order
  refine ⟨Batch.three h.aj h.kl h.bw ⟨ak,al,dk,dl⟩ ⟨ab,aw,bd.symm,dw⟩
    ⟨bk.symm,kw,bl.symm,lw⟩,?_,?_⟩
  · simp [ground_more,ground_one,ay.symm,yd,yk,yl,by'.symm,yw]
  intro t m n
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair] at n ⊢

theorem Short.pays_mid (h : Short G a b y d i) (m : ({a,b} : Row α) ∈ M) :
    Services G y M {i,d} := by
  intro t v n
  rcases h.edges _ v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair,m] at n ⊢

end Representatives.Positions.Forests.ApexProof
