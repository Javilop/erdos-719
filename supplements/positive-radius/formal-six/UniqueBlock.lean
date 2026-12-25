module

public import UniqueProduct
import all PrivateDirections

/-! A witness avoiding the target is charged at most two changed representatives per marked face. A light witness saves at least two more. Marks in distinct parts are disjoint. -/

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


def Mark (Y : Scene 4 F M) (I : Piece α) (t : Row α) (a : α) :=
  ∃ s, Available Y I s ∧ ∃ p, Uses s p ∧ t.erase a ⊆ p

def marks (Y : Scene 4 F M) (I : Piece α) (t : Row α) :=
  t.filter (Mark Y I t)

theorem mem_marks : a ∈ marks Y I t ↔ a ∈ t ∧ Mark Y I t a := mem_filter

theorem marks_sub (Y : Scene 4 F M) (I : Piece α) (t : Row α) : marks Y I t ⊆ t :=
  filter_subset _ _

def Free (Y : Scene 4 F M) (I : Piece α) (t : Row α) :=
  ∃ s, Available Y I s ∧ #(I \ rows s) ≤ 2 * #(marks Y I t) ∧ ∀ e ∈ s, Avoid 4 t e.1

def Light (Y : Scene 4 F M) (I : Piece α) (t : Row α) :=
  ∃ s, Available Y I s ∧ #(I \ rows s) ≤ 2 ∧ ∃ e ∈ s, t ≠ e.1 ∧ t ≠ e.2 ∧
    ∀ f ∈ s, f ≠ e → Avoid 4 t f.1

theorem initial_free (Y : Scene 4 F M) (I : Piece α) (t : Row α)
    (h : ∀ e ∈ initial Y I, Avoid 4 t e.1) : Free Y I t :=
  ⟨_,walk_init _ _,by simp [initial_rows],h⟩

theorem marks_pos (a : #t = 4) (m : Available Y I s₁) (g : e₁ ∈ s₁)
    (h : Touch 4 t e₁.1) : 0 < #(marks Y I t) := by
  obtain ⟨b,i,j⟩ : ∃ b ∈ t, t.erase b ⊆ e₁.1 := by
    by_cases q : t ⊆ e₁.1
    · obtain ⟨b,i⟩ := card_pos.mp (by omega : 0 < #t)
      exact ⟨b,i,(erase_subset _ _).trans q⟩
    obtain ⟨b,i,d⟩ := not_subset.mp q
    exact ⟨b,i,fun _ l => by_contra fun ng =>
      (mem_erase.mp l).1 (touch_only a h (mem_erase.mp l).2 ng i d)⟩
  exact card_pos.mpr ⟨b,mem_marks.mpr ⟨i,s₁,m,_,Uses.first g,j⟩⟩

theorem cheap_free (a : #t = 4) (m : Available Y I s₁) (c : #(I \ rows s₁) ≤ 2)
    (h : ∀ e ∈ s₁, Avoid 4 t e.1) : Free Y I t := by
  by_cases g : ∀ e ∈ initial Y I, Avoid 4 t e.1
  · exact initial_free _ _ _ g
  push Not at g
  obtain ⟨e,j,k⟩ := g
  have p := marks_pos a (walk_init Y I) j (by_contra fun b => k (not_touch.mp b))
  exact ⟨_,m,by omega,h⟩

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
    · obtain ⟨s,h,_,l⟩ := (by_contra (fun n => ng ⟨C,c,n⟩) : Free Y C t)
      exact ⟨s,fun _ => ⟨h,l⟩⟩
    exact ⟨∅,fun x => False.elim (c x)⟩
  choose S h using q
  obtain ⟨v,b⟩ := assembled d o (S := S) (fun _ c => (h _ c).1)
  obtain ⟨u,i,l⟩ := maximum_owns Y.frame.size b v.sub v.pk a
  obtain ⟨e,j,rfl⟩ := mem_rows.mp i
  obtain ⟨C,c,x⟩ := mem_biUnion.mp j
  exact disjoint_tests (rev l) ((h C c).2 e x)

theorem within_six (d : Division Y M B') (o : Best Y) (a : #t = 4) (i : I ∈ B')
    (l : #(I \ rows (S I)) ≤ 2) (m : 2 ≤ #(marks Y I t))
    (h : ∀ C ∈ B', I ≠ C → #(C \ rows (S C)) ≤ 2 * #(marks Y C t)) :
    #(M \ rows (B'.biUnion S)) ≤ 6 := by
  let L := fun C => C \ rows (S C)
  have cost : M \ rows (B'.biUnion S) ⊆ B'.biUnion L := by
    intro x e
    obtain ⟨i,j⟩ := mem_sdiff.mp e
    obtain ⟨C,c,k⟩ := d.cover _ i
    refine mem_biUnion.mpr ⟨C,c,mem_sdiff.mpr ⟨k,fun g => j ?_⟩⟩
    obtain ⟨z,f,rfl⟩ := mem_rows.mp g
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨C,c,f⟩)
  have sum : ∑ C ∈ B', #(marks Y C t) ≤ 4 := by
    rw [←card_biUnion (fun _ e _ f n => marks_disjoint d o e f n a),←a]
    exact card_le_card (biUnion_subset.mpr fun _ _ => marks_sub _ _ _)
  have rest : ∑ C ∈ B'.erase I, #(L C) ≤
      ∑ C ∈ B'.erase I, (#(marks Y C t) + #(marks Y C t)) := by
    apply sum_le_sum
    intro C c
    rw [←two_mul]
    exact h _ (mem_erase.mp c).2 (mem_erase.mp c).1.symm
  have f := (card_le_card cost).trans card_biUnion_le
  rw [←sum_erase_add _ _ i] at f sum
  rw [sum_add_distrib] at rest
  apply f.trans
  apply (Nat.add_le_add rest l).trans
  have b : ∑ C ∈ B'.erase I, #(marks Y C t) ≤ 2 := by
    apply Nat.le_of_add_le_add_right (c := 2)
    exact (Nat.add_le_add_left m _).trans sum
  exact Nat.add_le_add_right (Nat.add_le_add b b) 2

theorem second_blocker (d : Division Y M B') (o : Best Y) (a : t ∈ F) (i : I ∈ B')
    (l : Light Y I t) (m : 2 ≤ #(marks Y I t)) : ∃ J ∈ B', I ≠ J ∧ ¬Free Y J t := by
  by_contra ng
  obtain ⟨s,x,w,e,g,p,q,r⟩ := l
  have choose (C : Piece α) : ∃ z, C ∈ B' →
      Available Y C z ∧ (C = I → z = s) ∧
      (I ≠ C → #(C \ rows z) ≤ 2 * #(marks Y C t) ∧ ∀ f ∈ z, Avoid 4 t f.1) := by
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
    exact ((h _ c).2.2 n).2 _ y
  have em := mem_image_of_mem Prod.fst eg
  obtain ⟨u,k,c⟩ := maximum_owns Y.frame.size b v.sub v.pk a
  obtain ⟨f,g',rfl⟩ := mem_rows.mp k
  obtain rfl : f = e := by_contra fun ng => disjoint_tests (rev c) (avoid _ g' ng)
  have j : Private 4 F (rows (B'.biUnion S)) f.1 t := by
    refine ⟨a,?_,c,?_⟩
    · intro l
      obtain ⟨z,y,w⟩ := mem_rows.mp l
      have n : z ≠ f := fun u => p (w.symm.trans (congrArg Prod.fst u))
      exact avoids_ne (o.opt.family.size _ a) (avoid _ y n) w.symm
    intro u y z
    obtain ⟨l,h',rfl⟩ := mem_rows.mp y
    exact avoid _ h' (fun g => z (congrArg Prod.fst g))
  have l := within_six (S := S) d o (Y.frame.size _ a) i
    (by rw [(h _ i).2.1 rfl];exact w) m (fun C c n => ((h _ c).2.2 n).1)
  obtain ⟨z,sz⟩ := o.opt.family.exactness _ v.sub v.pk b l _ em
  exact q ((sz.2 _ j).trans (sz.2 _ (v.private_row o.opt.family.size eg)).symm)

end PrivateCover.Full.Unique
