module

public import UniqueProduct
import all PrivateDirections

/-! Testing a target against all available local states. An unpaid blocker can offer a single contact with a different private choice. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

variable {B' : Finset (Piece α)} {s₁ s₂ s₃ : Roster α} {e₁ e₂ e₃ : Entry α}

variable {Y : Scene 4 F M} {S : Piece α → Roster α}


def Free (Y : Scene 4 F M) (I : Piece α) (t : Row α) :=
  ∃ s, Available Y I s ∧ ∀ e ∈ s, Avoid 4 t e.1

def Light (Y : Scene 4 F M) (I : Piece α) (t : Row α) :=
  ∃ s, Available Y I s ∧ ∃ e ∈ s, t ≠ e.1 ∧ t ≠ e.2 ∧
    ∀ f ∈ s, f ≠ e → Avoid 4 t f.1

def Mark (Y : Scene 4 F M) (I : Piece α) (t : Row α) (a : α) :=
  ∃ s, Available Y I s ∧ ∃ p, Uses s p ∧ t.erase a ⊆ p

def marks (Y : Scene 4 F M) (I : Piece α) (t : Row α) :=
  t.filter (Mark Y I t)

theorem mem_marks : a ∈ marks Y I t ↔ a ∈ t ∧ Mark Y I t a := mem_filter

theorem marks_sub (Y : Scene 4 F M) (I : Piece α) (t : Row α) : marks Y I t ⊆ t :=
  filter_subset _ _

variable [Nonempty α]

theorem marks_disjoint (d : Division Y M B') (o : Best Y) (i : I ∈ B') (j : J ∈ B')
    (n : I ≠ J) (size : #t = 4) : Disjoint (marks Y I t) (marks Y J t) := by
  apply disjoint_left.mpr
  intro a x y
  obtain ⟨b,_,h,_,p,r⟩ := mem_marks.mp x
  obtain ⟨_,_,g,_,q,l⟩ := mem_marks.mp y
  have v := pairwise_choices d o i j n h g p q
  have f := card_le_card (subset_inter r l)
  have := card_erase_add_one b
  unfold Avoid at v
  omega

theorem blocker (d : Division Y M B') (o : Best Y) (a : t ∈ F) :
    ∃ C ∈ B', ¬Free Y C t := by
  by_contra ng
  have q (C : Piece α) : ∃ s, C ∈ B' → Available Y C s ∧ ∀ e ∈ s, Avoid 4 t e.1 := by
    by_cases c : C ∈ B'
    · obtain ⟨s,h⟩ := (by_contra (fun n => ng ⟨C,c,n⟩) : Free Y C t)
      exact ⟨s,fun _ => h⟩
    exact ⟨∅,fun x => False.elim (c x)⟩
  choose S h using q
  obtain ⟨_,b⟩ := assembled d o (S := S) (fun _ c => (h _ c).1)
  obtain ⟨u,i,l⟩ := b.owns a
  obtain ⟨e,j,rfl⟩ := mem_rows.mp i
  obtain ⟨C,c,x⟩ := mem_biUnion.mp j
  exact disjoint_tests (rev l) ((h C c).2 e x)

theorem second_blocker (d : Division Y M B') (o : Best Y) (a : t ∈ F) (i : I ∈ B')
    (l : Light Y I t) : ∃ J ∈ B', I ≠ J ∧ ¬Free Y J t := by
  by_contra ng
  obtain ⟨s,x,e,g,p,q,r⟩ := l
  have choose (C : Piece α) : ∃ z, C ∈ B' →
      Available Y C z ∧ (C = I → z = s) ∧ (I ≠ C → ∀ f ∈ z, Avoid 4 t f.1) := by
    by_cases c : C ∈ B'
    swap
    · exact ⟨∅,fun x => False.elim (c x)⟩
    by_cases n : I = C
    · subst C
      exact ⟨s,fun _ => ⟨x,fun _ => rfl,fun y => False.elim (y rfl)⟩⟩
    obtain ⟨z,h,b⟩ := (by_contra (fun u => ng ⟨C,c,n,u⟩) : Free Y C t)
    exact ⟨z,fun _ => ⟨h,fun k => False.elim (n k.symm),fun _ => b⟩⟩
  choose S h using choose
  obtain ⟨v,b⟩ := assembled d o (S := S) (fun _ c => (h _ c).1)
  have eg : e ∈ B'.biUnion S := mem_biUnion.mpr ⟨I,i,by rw [(h _ i).2.1 rfl];exact g⟩
  have avoid : ∀ f ∈ B'.biUnion S, f ≠ e → Avoid 4 t f.1 := by
    intro f m z
    obtain ⟨C,c,y⟩ := mem_biUnion.mp m
    by_cases n : I = C
    · subst C
      rw [(h _ i).2.1 rfl] at y
      exact r _ y z
    exact (h _ c).2.2 n _ y
  have em := mem_image_of_mem Prod.fst eg
  obtain ⟨u,k,c⟩ := b.owns a
  obtain ⟨f,m,rfl⟩ := mem_rows.mp k
  obtain rfl : f = e := by_contra fun ng => disjoint_tests (rev c) (avoid _ m ng)
  have j : Private 4 F (rows (B'.biUnion S)) f.1 t := by
    refine ⟨a,?_,c,?_⟩
    · intro l
      obtain ⟨z,y,w⟩ := mem_rows.mp l
      have n : z ≠ f := fun u => p (w.symm.trans (congrArg Prod.fst u))
      exact avoids_ne (o.opt.family.size _ a) (avoid _ y n) w.symm
    intro u y z
    obtain ⟨l,h',rfl⟩ := mem_rows.mp y
    exact avoid _ h' (fun g => z (congrArg Prod.fst g))
  obtain ⟨z,sz⟩ := b.sits em
  exact q ((sz.2 _ j).trans (sz.2 _ (v.private_row o.opt.family eg)).symm)

end PrivateCover.Full.Unique
