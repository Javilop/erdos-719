module

public import ApexUnequal

/-! Two long paths. Different choices when the inner edges coincide avoid every collision. -/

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


theorem Long.other (h : Long G a d x b l w v) :
    Batch G {{b,l},{a,w},{d,v}} 3 ∧ x ∉ ground ({{b,l},{a,w},{d,v}} : Family α) ∧
    Services G x {{b,l},{a,w},{d,v}} {b,w,v} := by
  obtain ⟨ad,ax,ab,al,aw,av,dx,db,dl,dw,dv,xb,xl,xw,xv,bl,bw,bv,lw,lv,wv⟩ := h.order
  refine ⟨Batch.three h.jk h.al h.bw ⟨ab.symm,bw,al.symm,lw⟩ ⟨db.symm,bv,dl.symm,lv⟩
    ⟨ad,av,dw.symm,wv⟩,?_,?_⟩
  · simp [ground_more,ground_one,ax.symm,dx.symm,xb,xl,xw,xv]
  intro t m n
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair] at n ⊢

theorem long_same (h : Long G a b y d i j k) (g : Long D a d x b l w v)
    (e : ({i,j} : Row α) = {l,w}) :
    Disjoint ({{a,d},{i,j},{b,k}} : Family α) ({{b,l},{a,w},{d,v}} : Family α) := by
  obtain ⟨ab,ay,ad,ai,aj,ak,by',bd,bi,bj,bk,yd,yi,yj,yk,di,dj,dk,ij,ik,jk⟩ := h.order
  obtain ⟨gad,gax,gab,gal,gaw,gav,gdx,gdb,gdl,gdw,gdv,gxb,gxl,gxw,gxv,gbl,gbw,gbv,glw,glv,gwv⟩ := g.order
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl | rfl <;> simp only [pair_ident] at e n <;> grind only

theorem long_diff (h : Long G a b y d i j k) (g : Long D a d x b l w v)
    (e : ({i,j} : Row α) ≠ {l,w}) :
    Disjoint ({{b,d},{i,j},{a,k}} : Family α) ({{a,b},{l,w},{d,v}} : Family α) := by
  obtain ⟨ab,ay,ad,ai,aj,ak,by',bd,bi,bj,bk,yd,yi,yj,yk,di,dj,dk,ij,ik,jk⟩ := h.order
  obtain ⟨gad,gax,gab,gal,gaw,gav,gdx,gdb,gdl,gdw,gdv,gxb,gxl,gxw,gxv,gbl,gbw,gbv,glw,glv,gwv⟩ := g.order
  apply disjoint_left.mpr
  intro t m n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl | rfl | rfl <;> simp only [ne_eq,pair_ident] at e n <;> grind only

theorem Hard.long_long (o : Hard F) (h : Long (link F {x}) a b y d i j k)
    (g : Long (link F {y}) a d x b l w v) : False := by
  by_cases e : ({i,j} : Row α) = {l,w}
  · obtain ⟨p,m,s⟩ := h.triad
    obtain ⟨q,n,t⟩ := g.other
    apply o.dual (C := {a,d,j}) (H := {b,w,v}) h.ai.avoid_right p q Paid.empty m n
      (long_same h g e) (by decide)
    · rw [Nat.add_zero];exact Nat.add_le_add card_le_three card_le_three
    · exact s.more (subset_union_left.trans subset_union_left)
    · exact t.more (subset_union_right.trans subset_union_left)
    intro z f
    rcases h.contacts o.size f with rfl | rfl | rfl <;> simp
  obtain ⟨p,m,s⟩ := h.swap.triad
  obtain ⟨q,n,t⟩ := g.triad
  apply o.dual (C := {b,d,j}) (H := {a,b,w}) h.ai.avoid_right p q Paid.empty m n
    (long_diff h g e) (by decide)
  · rw [Nat.add_zero];exact Nat.add_le_add card_le_three card_le_three
  · exact s.more (subset_union_left.trans subset_union_left)
  · exact t.more (subset_union_right.trans subset_union_left)
  intro z f
  rcases h.contacts o.size f with rfl | rfl | rfl <;> simp

end Representatives.Positions.Forests.ApexProof
