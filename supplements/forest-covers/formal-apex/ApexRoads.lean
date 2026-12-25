module

public import ApexLeaves

/-! The path edges really belong to the initial forest. Membership of its leaves can occur only at the ends. -/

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


structure Tiny (D : Family α) (i j k : α) : Prop where
  ij : Adj D i j
  jk : Adj D j k

structure Road (D : Family α) (i j k l w : α) : Prop where
  ij : Adj D i j
  jk : Adj D j k
  kl : Adj D k l
  lw : Adj D l w

theorem Tiny.reverse (h : Tiny D i j k) : Tiny D k j i := ⟨h.jk.flip,h.ij.flip⟩

theorem Road.reverse (h : Road D i j k l w) : Road D w l k j i :=
  ⟨h.lw.flip,h.kl.flip,h.jk.flip,h.ij.flip⟩

theorem Short.points (h : Short G a b i j k) (v : z ∈ ground G) :
    z = a ∨ z = b ∨ z = i ∨ z = j ∨ z = k := by
  obtain ⟨_,m,n⟩ := mem_ground.mp v
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert,mem_singleton] at n <;> grind only

theorem Long.points (h : Long G a b i j k l w) (v : z ∈ ground G) :
    z = a ∨ z = b ∨ z = i ∨ z = j ∨ z = k ∨ z = l ∨ z = w := by
  obtain ⟨_,m,n⟩ := mem_ground.mp v
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_insert,mem_singleton] at n <;> grind only

theorem Tip.out (e : Tip D x b) (p : Seed F a D) : x ≠ a := fun g => p.apart (g ▸ e.edge.left)

theorem Seed.lift (p : Seed F a D) (e : Tip D x b) (r : Adj (link F {x}) i j)
    (u : a ≠ i) (v : a ≠ j) (s : b ≠ i) (t : b ≠ j) : Adj D i j := by
  apply And.intro r.1
  apply p.residual (e.out p) e.edge.1 (e.forces p.forest)
  exact (r.restrict (mem_sdiff.mpr ⟨r.left,by simp [u.symm,s.symm]⟩)
    (mem_sdiff.mpr ⟨r.right,by simp [v.symm,t.symm]⟩)).2

theorem Seed.tiny (p : Seed F a D) (e : Tip D x b) (h : Short (link F {x}) a b i j k) :
    Tiny D i j k := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  exact ⟨p.lift e h.ij ai aj bi bj,p.lift e h.jk aj ak bj bk⟩

theorem Seed.road (p : Seed F a D) (e : Tip D x b) (h : Long (link F {x}) a b i j k l w) :
    Road D i j k l w := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  exact ⟨p.lift e h.ij ai aj bi bj,p.lift e h.jk aj ak bj bk,
    p.lift e h.kl ak al bk bl,p.lift e h.lw al aw bl bw⟩

theorem Tip.not_between (e : Tip D x b) (v : Adj D i x) (w : Adj D x k) (l : i ≠ k) : False :=
  l ((e.only _ v.flip).trans (e.only _ w).symm)

theorem Seed.start (p : Seed F a D) (e : Tip D x b) (f : Tip D y d)
    (m : y ≠ b) (v : y ∈ ground (link F {x})) :
    (∃ i, Short (link F {x}) a b y d i) ∨ ∃ i j k, Long (link F {x}) a b y d i j k := by
  rcases p.forms e with ⟨i,j,k,h⟩ | ⟨i,j,k,l,w,h⟩
  · have r := p.tiny e h
    rcases ((h.points v).resolve_left (f.out p)).resolve_left m with z | z | z
    · subst y;exact .inl ⟨_,(f.only _ r.ij) ▸ h⟩
    · subst y;exact False.elim (f.not_between r.ij r.jk h.ends)
    subst y;exact .inl ⟨_,(f.only _ r.jk.flip) ▸ h.reverse⟩
  have r := p.road e h
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  rcases ((h.points v).resolve_left (f.out p)).resolve_left m with z | z | z | z | z
  · subst y;exact .inr ⟨_,_,_,(f.only _ r.ij) ▸ h⟩
  · subst y;exact False.elim (f.not_between r.ij r.jk ik)
  · subst y;exact False.elim (f.not_between r.jk r.kl jl)
  · subst y;exact False.elim (f.not_between r.kl r.lw kw)
  subst y;exact .inr ⟨_,_,_,(f.only _ r.lw.flip) ▸ h.reverse⟩

end Representatives.Positions.Forests.ApexProof
