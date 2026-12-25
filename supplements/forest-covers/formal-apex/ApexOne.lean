module

public import ApexBooks

/-! A local test using a matching at a point and one row away from it. -/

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


def Separate (a b c d : α) := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

theorem Batch.one (h : Adj G a b) : Batch G {{a,b}} 1 :=
  ⟨singleton_subset_iff.mpr h.2,single_matching _,card_singleton _⟩

theorem ground_one (t : Row α) : ground ({t} : Family α) = t := by simp [ground]

theorem Batch.two (p : Adj G a b) (q : Adj G c d) (r : Separate a b c d) :
    Batch G {{a,b},{c,d}} 2 := by
  apply (Batch.one q).more p <;> simp [ground,not_or]
  · exact ⟨r.1,r.2.1⟩
  exact r.2.2

theorem Batch.three (p : Adj G a b) (q : Adj G c d) (r : Adj G e f)
    (u : Separate a b c d) (v : Separate a b e f) (w : Separate c d e f) :
    Batch G {{a,b},{c,d},{e,f}} 3 := by
  apply (Batch.two q r w).more p <;>
    simp only [ground_more,ground_one,mem_union,mem_insert,mem_singleton,not_or]
  · exact ⟨⟨u.1,u.2.1⟩,v.1,v.2.1⟩
  exact ⟨u.2.2,v.2.2⟩

omit [DecidableEq α] in
theorem Paid.row (o : #t = 3) : Paid (t.powersetCard 2) 3 := by
  refine ⟨fun _ m => (mem_powersetCard.mp m).2,?_⟩
  rw [card_powersetCard,o];decide

theorem row_hit (w : 2 ≤ #(u ∩ t)) : Hits (t.powersetCard 2) u := by
  obtain ⟨q,m,o⟩ := le_card_iff_exists_subset_card.mp w
  exact ⟨q,mem_powersetCard.mpr ⟨m.trans inter_subset_right,o⟩,m.trans inter_subset_left⟩

theorem erase_link (i : t ∈ F) (e : x ∈ t) : t.erase x ∈ link F {x} :=
  mem_point_link.mpr ⟨notMem_erase _ _,by rw [insert_erase e];exact i⟩

theorem Hard.plus_one (h : Hard F) (m : t ∈ F) (e : x ∉ t)
    (p : Batch (link F {x}) J 3) (q : ∀ u ∈ J, ¬ u ⊆ t)
    (c : #C ≤ 2) (r : ∀ u ∈ link F {x}, u ∈ J ∨ u ⊆ t ∨ Meet C u) : False := by
  have v := p.pay h.size
  have a : Clear {t} (cone x J) := by
    intro u i l
    rw [mem_singleton.mp i] at l
    obtain ⟨_,j,k⟩ := covered_outside v.pairs e l
    exact q _ j k
  apply h.block ((Packed.one m).join p.pack h.size a)
    (((Paid.row (h.size _ m)).join v).join (Paid.spokes_at x C)) (by decide) (by omega)
  intro u i l
  rcases touches_union.mp l with l | l
  · obtain ⟨_,j,k⟩ := l
    rw [mem_singleton.mp j] at k
    exact (row_hit k).mono (subset_union_left.trans subset_union_left)
  by_cases b : x ∈ u
  swap
  · exact (covered_outside v.pairs b l).mono (subset_union_right.trans subset_union_left)
  have f := erase_link i b
  rw [←insert_erase b]
  rcases r _ f with s | s | s
  · exact (hit_paid s x).mono (subset_union_right.trans subset_union_left)
  · have g := mem_powersetCard.mpr ⟨s,point_link_sets h.size x _ f⟩
    exact (hit_paid g x).mono (subset_union_left.trans subset_union_left)
  exact (hit_spoke s (notMem_erase _ _)).mono subset_union_right

end Representatives.Positions.Forests.ApexProof
