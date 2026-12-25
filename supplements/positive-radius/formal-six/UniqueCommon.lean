module

public import UniqueDemand
import all PrivateDirections

/-! A common pair, when present, is unique. This gives a grid invoice without a separate top and star dichotomy. -/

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

variable [Nonempty α] {Y : Scene 4 F M}

variable {C : Row α} {k k' : Row α → α}


structure Shared (Y : Scene 4 F M) (I : Piece α) (R : Row α) : Prop where
  size : #R = 2
  all : ∀ u ∈ I, R ⊆ Y.base u

theorem Spread.common (g : Spread Y I C) (m : Shared Y I R) (n : Shared Y I H) :
    R = H := by
  have b := g.size
  obtain ⟨u,i⟩ := card_pos.mp (by omega : 0 < #I)
  have f := card_erase_add_one i
  obtain ⟨v,j⟩ := card_pos.mp (by omega : 0 < #(I.erase u))
  obtain ⟨a,d⟩ := mem_erase.mp j
  have l := (g.edges u i v d a.symm).1.common
  have p : ∀ z, Shared Y I z → z = u ∩ v := by
    intro z x
    apply eq_of_subset_of_card_le
    · exact fun _ y => mem_inter.mpr ⟨(Y.base_mem.mp (x.all u i y)).1,
        (Y.base_mem.mp (x.all v d y)).1⟩
    rw [x.size]
    omega
  exact (p R m).trans (p H n).symm

theorem Spread.sep (g : Spread Y I C) (m : Shared Y I R) : Disjoint R C := by
  have b := g.size
  obtain ⟨u,i⟩ := card_pos.mp (by omega : 0 < #I)
  exact disjoint_left.mpr fun x l j => g.outside u i _ j (m.all _ i l)

theorem Ready.core (h : Ready Y I C k b) (init : Ready Y I C Y.drop d) (g : Spread Y I C)
    (s : #t = 4) (m : ¬ Hits (I.image Y.base) t) (n : ¬ Free Y I t)
    (l : b ∈ t) (bound : cost Y I k ≤ 2) :
    Light Y I t ∧ 2 ≤ #(marks Y I t) ∧
      (#(marks Y I t) = 2 → Shared Y I (label Y I t).1 ∧ (label Y I t).2 ⊆ C) := by
  obtain ⟨u,i,a,p,q⟩ := h.selected g s m n l (.inl bound)
  have x := h.assignment.maps _ i
  have y := h.assignment.member
  have e := (h.assignment.spare _ i).symm
  have d : t ∩ C ⊆ {b,k u} := by
    intro z j
    exact by_contra fun ng =>
      g.outside u i z (mem_inter.mp j).2 (q (mem_sdiff.mpr ⟨(mem_inter.mp j).1,ng⟩))
  have r := h.both i l a p
  have w := pair_size e
  refine ⟨h.spatial g m i d bound,w ▸ card_le_card r,fun k' => ?_⟩
  have f := eq_of_subset_of_card_le r (by omega)
  change Shared Y I (t \ marks Y I t) ∧ marks Y I t ⊆ C
  have z := card_sdiff_add_card_eq_card (marks_sub Y I t)
  rw [←f]
  refine ⟨⟨by rw [f];omega,?_⟩,insert_subset y (singleton_subset_iff.mpr x)⟩
  intro v j
  obtain ⟨k₂,h₂,e₂⟩ := init.prescribe g y x e j
  obtain ⟨u',i',a',_,q'⟩ := h₂.selected g s m n l (.inr (w ▸ card_le_card r))
  have z' := d (mem_inter.mpr ⟨a',h₂.assignment.maps _ i'⟩)
  have f' := mem_singleton.mp ((mem_insert.mp z').resolve_left (h₂.assignment.spare _ i'))
  have e' := h₂.assignment.inj i' j (f'.trans e₂.symm)
  rw [f',e'] at q'
  exact q'

theorem Ready.price (h : Ready Y I C Y.drop b) (g : Spread Y I C)
    {Q : Roster α} (z : ∀ e : Entry α, Shared Y I e.1 → e.2 ⊆ C → e ∈ Q) :
    Price Y I Q (2 * #I) := by
  refine ⟨I.image Y.base,⟨?_,?_⟩,by have := card_image_le (s := I) (f := Y.base);omega⟩
  · intro p i
    obtain ⟨u,j,rfl⟩ := mem_image.mp i
    rw [Y.base_size (g.single j)]
  intro t i m
  by_cases n : Free Y I t
  · exact .inl n
  obtain ⟨u,j,a,_⟩ := h.hit g m n (Y.frame.size _ i) (.inl ((cost_start _ _).le.trans (by decide)))
  obtain ⟨_,h₂,cost,_⟩ := h.free g (h.assignment.maps _ j) (cost_start _ _).le (by decide)
  obtain ⟨l,r,q⟩ := h₂.core h g (Y.frame.size _ i) m n a (cost.trans (by decide))
  exact .inr ⟨l,r,fun s => z _ (q s).1 (q s).2⟩

theorem from_many (o : Opt F M) (s : I ⊆ M) (n : 3 ≤ #I) (e : CliqueB Y I) :
    HasDeal Y I := by
  obtain ⟨C,b,g,a,d⟩ := column_data o s n e
  have h := g.start a d
  by_cases x : ∃ R, Shared Y I R
  · obtain ⟨R,j⟩ := x
    apply grid_deal R C (s₁ := ({R} : Piece α) ×ˢ C.powerset) _ j.size g.count
      (g.sep j) (by omega)
    · intro l m
      exact ⟨mem_singleton.mp (mem_product.mp m).1,mem_powerset.mp (mem_product.mp m).2⟩
    exact h.price g (fun _ z w =>
      mem_product.mpr ⟨mem_singleton.mpr (g.common z j),mem_powerset.mpr w⟩)
  obtain ⟨A,r,f⟩ := h.price g (Q := ∅) (fun _ z _ => False.elim (x ⟨_,z⟩))
  exact clear_deal ⟨A,r,by omega⟩

theorem local_deal (o : Opt F M) (s : I ⊆ M) (x : Shape4 Y I) :
    HasDeal Y I := by
  cases x with
  | one i => exact from_single o i
  | pairA a => exact from_pairA o a
  | pairB b => exact from_pairB o b
  | path a b => exact from_path o a b
  | tri a b n => exact from_triangle o a b n
  | many n e => exact from_many o s n e

end PrivateCover.Full.Unique
