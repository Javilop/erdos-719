module

public import ThreeIncidence
import all PrivateDirections

/-! Choose one endpoint of every difficult incidence by Hall, then fill unclaimed A pairs consistently. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Three
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}


variable [Nonempty α] {Y : Scene 3 F M}

structure Tasks (Y : Scene 3 F M) (A : Finset (Row α)) (tag : Row α → Prop) : Prop where
  serve : ∀ u v, Work Y A u v → tag u ∨ tag v
  apart : ∀ u v, TypeA Y u v → Due Y A u → tag u → tag v → False

def Assign (Y : Scene 3 F M) (A : Finset (Row α))
    (f : Finset (Row α) → Finset (Row α)) (u : Row α) :=
  ∃ E ∈ hardEdges Y A, u ∈ E ∧ f E = team Y u

theorem tasks (Y : Scene 3 F M) (A : Finset (Row α)) : ∃ tag, Tasks Y A tag := by
  obtain ⟨f,x,y⟩ := Routing.sparse_choice (sparse Y A) (fun _ _ _ => True)
  let tag (u) := (InUse Y A u ∧ ¬ Risk Y A u) ∨ Assign Y A f u
  have serve (u v) (j : Work Y A u v) : tag u ∨ tag v := by
    by_cases g : Risk Y A u
    swap
    · exact .inl (.inl ⟨⟨v,j⟩,g⟩)
    by_cases h : Risk Y A v
    swap
    · exact .inr (.inl ⟨⟨u,j.turn⟩,h⟩)
    have i : ({u,v} : Finset (Row α)) ∈ hardEdges Y A :=
      mem_hardEdges.mpr ⟨_,_,⟨j,g,h⟩,rfl⟩
    obtain ⟨w,p,m⟩ := mem_image.mp (x _ i)
    rcases mem_insert.mp p with rfl | q
    · exact .inl (.inr ⟨_,i,mem_insert_self _ _,m.symm⟩)
    rw [mem_singleton.mp q] at m
    exact .inr (.inr ⟨_,i,by simp,m.symm⟩)
  have used (u) (h : tag u) : InUse Y A u := by
    rcases h with j | ⟨_,i,p,_⟩
    · exact j.1
    obtain ⟨v,t',_⟩ := ends i p
    exact ⟨v,t'.1⟩
  refine ⟨tag,serve,?_⟩
  intro u v z d' j g
  have a' : Risk Y A u := ⟨d',v,z,used _ g⟩
  have b' : Risk Y A v := ⟨(due_iff z).mp d',u,z.symm,used _ j⟩
  obtain ⟨I,i,h',e₁⟩ := j.resolve_left (fun q => q.2 a')
  obtain ⟨J,l',k',e₂⟩ := g.resolve_left (fun q => q.2 b')
  have e : I = J := by_contra (fun n => y I i J l' n (by rw [e₁,e₂,team_same z]) trivial)
  obtain ⟨w,n,r⟩ := ends i h'
  rw [←e,r,mem_insert,mem_singleton] at k'
  rw [k'.resolve_left z.1.ne.symm] at z
  exact z.tips n.1.typeB.2

structure Policy (Y : Scene 3 F M) (A : Finset (Row α)) (act : Row α → Prop) : Prop where
  work : ∀ u v, Work Y A u v → act u ∨ act v
  cover : ∀ u v, TypeA Y u v → act u ∨ act v
  default : ∀ u v, TypeA Y u v → Due Y A u → act u → act v → False
  other : ∀ u, NoA Y u → (act u ↔ ¬ Owed Y A u)

theorem assignment (Y : Scene 3 F M) (A : Finset (Row α)) : ∃ act, Policy Y A act := by
  obtain ⟨tag,g⟩ := tasks Y A
  let act (u) := if HasA Y u then tag u ∨
    ((∀ v ∈ team Y u, ¬tag v) ∧ pick (team Y u) = u) else ¬Owed Y A u
  have here (u) (h : HasA Y u) (x : tag u) : act u := by
    unfold act
    rw [ite_eq_left h]
    exact .inl x
  refine ⟨act,fun u v h => (g.serve u v h).imp (here u h.2.1) (here v h.2.2),?_,?_,?_⟩
  · intro u v h
    by_cases x : tag u
    · exact .inl (here _ ⟨_,h⟩ x)
    by_cases y : tag v
    · exact .inr (here _ ⟨_,h.symm⟩ y)
    have i : ∀ p ∈ team Y u, ¬tag p := by simp [team_eq h,x,y]
    have j := pick_mem (show (team Y u).Nonempty from ⟨_,team_in Y u⟩)
    have s := team_eq h
    have j : pick (team Y u) = u ∨ pick (team Y u) = v := by
      rw [s] at j ⊢;simpa only [mem_insert,mem_singleton] using j
    unfold act
    rw [ite_eq_left (show HasA Y u from ⟨_,h⟩),ite_eq_left (show HasA Y v from ⟨_,h.symm⟩),
      ←team_same h]
    exact j.imp (fun a' => .inr ⟨i,a'⟩) (fun a' => .inr ⟨i,a'⟩)
  · intro u v h d' x y
    unfold act at x y
    rw [ite_eq_left (show HasA Y u from ⟨_,h⟩)] at x
    rw [ite_eq_left (show HasA Y v from ⟨_,h.symm⟩),←team_same h] at y
    rcases x with a' | a' <;> rcases y with b' | b'
    · exact g.apart _ _ h d' a' b'
    · exact b'.1 _ (team_in _ _) a'
    · exact a'.1 v (by rw [team_eq h];simp) b'
    exact h.1.ne (a'.2.symm.trans b'.2)
  intro u n
  unfold act
  rw [ite_eq_right (show ¬HasA Y u from n)]

end PrivateCover.Full.Three
