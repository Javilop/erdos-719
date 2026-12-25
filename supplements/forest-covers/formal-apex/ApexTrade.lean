module

public import ApexPrune

/-! A two-leaf exchange. Each side pays one edge which is needed by the opposite side. -/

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


structure Offer (G J : Family α) (give ask C : Row α) (n : ℕ) : Prop where
  plan : Batch G J n
  give_mem : give ∈ J
  cost : #C ≤ n
  close : ∀ t ∈ G, t ∈ J ∨ t = ask ∨ Meet C t

omit [DecidableEq α] in
theorem Offer.honour (p : Offer G J s t C m) (q : J ⊆ M) (r : t ∈ M) (z : α) :
    Services G z M C := by
  intro u i _
  rcases p.close _ i with j | j | j
  · exact .inl (q j)
  · exact .inl (j.symm ▸ r)
  exact .inr j

theorem away_mono (p : x ∉ ground G) (s : J ⊆ G) : x ∉ ground J := by
  intro m
  obtain ⟨_,i,j⟩ := mem_ground.mp m
  exact p (in_ground (s i) j)

theorem Hard.twins (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (p : Batch (link F {x}) J m) (q : Batch (link F {y}) R n)
    (v : Paid E (m+n-(#C+#H))) (u : Disjoint J R)
    (l : 0 < m+n) (b : #C+#H ≤ m+n)
    (s : Services (link F {x}) y (J ∪ R ∪ E) C)
    (t : Services (link F {y}) x (J ∪ R ∪ E) H) : False := by
  apply o.dual d p q v (away_mono e p.subset)
    (away_mono (fun m => e (linked m)) q.subset) u l (by omega) s t
  exact fun _ f => False.elim (e (link_row_pair o.size f).left)

theorem Hard.trade (o : Hard F) (e : y ∉ ground (link F {x})) (d : x ≠ y)
    (p : Offer (link F {x}) J s t C m) (q : Offer (link F {y}) R t s H n)
    (u : Disjoint J R) : False := by
  have v := card_pos.mpr (show J.Nonempty from ⟨_,p.give_mem⟩)
  rw [p.plan.count] at v
  apply o.dual (C := C) (H := H) d p.plan q.plan Paid.empty (away_mono e p.plan.subset)
    (away_mono (fun m => e (linked m)) q.plan.subset) u (by omega)
  · have := p.cost
    have := q.cost
    omega
  · exact p.honour (subset_union_left.trans subset_union_left)
      (mem_union_left _ (mem_union_right _ q.give_mem)) y
  · exact q.honour (subset_union_right.trans subset_union_left)
      (mem_union_left _ (mem_union_left _ p.give_mem)) x
  exact fun _ f => False.elim (e (link_row_pair o.size f).left)

theorem Short.ends_offer (h : Short G a b i j k) :
    Offer G {{b,i},{a,k}} {b,i} {a,i} {j,b} 2 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.bi h.ak ⟨ab.symm,bk,ai.symm,ik⟩,
    mem_insert_self _ _,card_le_two,?_⟩
  intro t m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [meet_pair]

theorem Long.ends_offer (h : Long G a b i j k l w) (r : t = {j,k} ∨ t = {k,l}) :
    Offer G {{b,i},{a,w},t} {b,i} {a,i} {j,l,b} 3 := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  refine ⟨?_,mem_insert_self _ _,card_le_three,?_⟩
  · rcases r with rfl | rfl
    · exact Batch.three h.bi h.aw h.jk ⟨ab.symm,bw,ai.symm,iw⟩
        ⟨bj,bk,ij,ik⟩ ⟨aj,ak,jw.symm,kw.symm⟩
    exact Batch.three h.bi h.aw h.kl ⟨ab.symm,bw,ai.symm,iw⟩
      ⟨bk,bl,ik,il⟩ ⟨ak,al,kw.symm,lw.symm⟩
  intro v m
  rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [meet_pair]

end Representatives.Positions.Forests.ApexProof
