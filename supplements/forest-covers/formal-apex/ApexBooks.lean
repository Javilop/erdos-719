module

public import ApexSymmetry

/-! Combining disjoint packings and payments. Counts on payments are upper bounds. -/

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


variable {m' n' : ℕ}

structure Packed (F A : Family α) (m : ℕ) : Prop where
  rows : A ⊆ F
  apart : SeparatedRows 2 A
  size : #A = m

def Clear (A B : Family α) := ∀ t ∈ A, ¬Neighbour 2 B t

structure Paid (B : Family α) (n : ℕ) : Prop where
  pairs : Sets 2 B
  cost : #B ≤ n

theorem Clear.flip (h : Clear A B) : Clear B A := by
  rintro t i ⟨u,j,k⟩
  exact h u j ⟨_,i,by rw [inter_comm];exact k⟩

theorem touches_union : Neighbour 2 (A ∪ B) t ↔ Neighbour 2 A t ∨ Neighbour 2 B t := by
  constructor
  · rintro ⟨u,m,d⟩
    exact (mem_union.mp m).elim (fun i => .inl ⟨_,i,d⟩) (fun i => .inr ⟨_,i,d⟩)
  rintro (⟨u,m,d⟩|⟨u,m,d⟩)
  · exact ⟨u,mem_union_left _ m,d⟩
  exact ⟨u,mem_union_right _ m,d⟩

theorem Packed.join (p : Packed F A m) (q : Packed F B n) (o : Sets 3 F)
    (d : Clear A B) : Packed F (A ∪ B) (m+n) := by
  refine ⟨union_subset p.rows q.rows,?_,?_⟩
  · intro t i u j k
    rcases mem_union.mp i with l | l <;> rcases mem_union.mp j with r | r
    · exact p.apart _ l _ r k
    · exact lt_of_not_ge (fun e => d t l ⟨_,r,e⟩)
    · rw [inter_comm];exact lt_of_not_ge (fun e => d u r ⟨_,l,e⟩)
    exact q.apart _ l _ r k
  have a : Disjoint A B := disjoint_left.mpr fun t i j =>
    d _ i ⟨_,j,by rw [inter_self,o _ (p.rows i)];decide⟩
  rw [card_union_of_disjoint a,p.size,q.size]

theorem Packed.one (i : t ∈ F) : Packed F {t} 1 :=
  ⟨singleton_subset_iff.mpr i,by
    intro u j v k d
    exact False.elim (d ((mem_singleton.mp j).trans (mem_singleton.mp k).symm)),card_singleton _⟩

theorem Batch.pack (p : Batch (link F {x}) J m) : Packed F (cone x J) m :=
  ⟨cone_under p.subset,p.matchset.cone_rows x,(cone_size p.subset).trans p.count⟩

theorem Batch.pay (p : Batch (link F {x}) J m) (o : Sets 3 F) : Paid J m :=
  ⟨edge_sets (point_link_sets o x) p.subset,p.count.le⟩

theorem Paid.join (p : Paid A m) (q : Paid B n) : Paid (A ∪ B) (m+n) :=
  ⟨union_sets p.pairs q.pairs,(card_union_le _ _).trans (Nat.add_le_add p.cost q.cost)⟩

theorem Paid.spokes_at (x : α) (C : Row α) : Paid (spokes x (C.erase x)) #C :=
  ⟨spoke_size (notMem_erase x C),card_image_le.trans (card_le_card (erase_subset _ _))⟩

omit [DecidableEq α] in
theorem Paid.empty : Paid (∅ : Family α) 0 :=
  ⟨by simp [Sets],by simp⟩

theorem Paid.one (d : a ≠ b) : Paid ({{a,b}} : Family α) 1 :=
  ⟨by intro t m;rw [mem_singleton.mp m,card_pair_eq_two_iff.mpr d],(card_singleton _).le⟩

omit [DecidableEq α] in
theorem hit_above (h : Hits B t) (s : t ⊆ u) : Hits B u := by
  obtain ⟨q,m,l⟩ := h
  exact ⟨q,m,l.trans s⟩

theorem hit_paid (m : t ∈ B) (x : α) : Hits B (insert x t) := ⟨_,m,subset_insert _ _⟩

theorem hit_spoke (h : Meet C t) (n : x ∉ t) : Hits (spokes x (C.erase x)) (insert x t) := by
  obtain ⟨y,m,i⟩ := h
  exact spoke_hit (C := C.erase x) ⟨y,mem_erase.mpr ⟨fun e : y = x => n (e ▸ i),m⟩,i⟩ x

theorem Hard.block (h : Hard F) (p : Packed F A m) (q : Paid B n)
    (l : 0 < m) (b : n ≤ 2*m) (r : ∀ t ∈ F, Neighbour 2 A t → Hits B t) : False :=
  h.stuck ⟨A,p.rows,card_pos.mp (by rw [p.size];exact l),p.apart,B,q.pairs,
    by rw [p.size];exact q.cost.trans b,r⟩

end Representatives.Positions.Forests.ApexProof
