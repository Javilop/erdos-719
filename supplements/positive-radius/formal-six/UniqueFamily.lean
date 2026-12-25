module

public import BadSets
import all StarRestriction
import all PrivateDirections

/-! Subfamilies on at most three positions inherit the full single-position property from a local hypothesis. -/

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


structure Uniform (F : Finset (Row α)) : Prop where
  size : ∀ u ∈ F, #u = 4
  exactness : ∀ M ⊆ F, Packing 4 M → Maximum 4 F M → ∀ u ∈ M, ∃ p, Single 4 F M u p

structure Bounded (F M : Finset (Row α)) : Prop where
  size : ∀ u ∈ F, #u = 4
  exactness : ∀ N ⊆ F, Packing 4 N → Maximum 4 F N → #(M \ N) ≤ 6 →
    ∀ u ∈ N, ∃ p, Single 4 F N u p

theorem Uniform.bounded (g : Uniform F) (M : Finset (Row α)) : Bounded F M :=
  ⟨g.size,fun N i p q _ => g.exactness N i p q⟩

structure Opt (F M : Finset (Row α)) : Prop where
  family : Bounded F M
  sub : M ⊆ F
  pk : Packing 4 M
  mx : Maximum 4 F M

theorem Opt.sits (h : Opt F M) (hu : u ∈ M) : Sits 4 F M u :=
  h.family.exactness M h.sub h.pk h.mx (by simp) u hu

theorem Opt.singles_eq (h : Opt F M) : singles 4 F M = M := by
  ext i
  exact mem_singles.trans ⟨And.left,fun x => ⟨x,h.sits x⟩⟩

theorem Opt.on_subset (h : Opt F M) (s : I ⊆ M) (l : #I ≤ 3) :
    Uniform (remaining 4 F (M \ I)) ∧ Maximum 4 (remaining 4 F (M \ I)) I := by
  have size := h.family.size
  refine ⟨⟨fun _ a => size _ (mem_remaining.mp a).1,?_⟩,
    maximum_remaining size h.sub h.pk h.mx s⟩
  intro N a b c u e
  have ni := c _ (active h.sub h.pk s) (packing_subset h.pk s)
  have m := card_sdiff_add_card_eq_card s
  have z : Disjoint N (M \ I) := disjoint_left.mpr fun _ l => outside size (a l)
  have q : N ∪ (M \ I) ⊆ F :=
    union_subset (fun _ hz => (mem_remaining.mp (a hz)).1) (Subset.trans sdiff_subset h.sub)
  have f := restore b (packing_subset h.pk (sdiff_subset (s := M) (t := I))) a
  have bound : #M ≤ #(N ∪ (M \ I)) := by rw [card_union_of_disjoint z];omega
  have near : #(M \ (N ∪ (M \ I))) ≤ 6 := by
    have d : M \ (N ∪ (M \ I)) ⊆ I := by
      intro t y
      obtain ⟨a',v⟩ := mem_sdiff.mp y
      exact by_contra fun ng => v (mem_union_right _ (mem_sdiff.mpr ⟨a',ng⟩))
    exact (card_le_card d).trans (by omega)
  obtain ⟨p,hp⟩ := h.family.exactness _ q f
    (fun _ xr r => (h.mx _ xr r).trans bound) near u (mem_union_left _ e)
  exact ⟨p,by simpa only [Single,private_remaining size (outside size (a e))] using hp⟩

theorem Opt.frame (h : Opt F M) : Frame 4 F M := by
  have test : Tested 4 F M := by
    apply Submission.nearby_passes h.sub h.pk h.mx
    intro N a b c m u e
    obtain ⟨p,j⟩ := h.family.exactness N a b c (by omega) u e
    exact ⟨p,j.1⟩
  exact ⟨by decide,h.family.size,h.sub,h.pk,h.mx,test.1,testing h.family.size h.sub h.pk test⟩

theorem Opt.shift (h : Opt F M) (e : u ∈ M) (i : Private 4 F M u p) :
    ∀ v ∈ changeRow M u p, Sits 4 F (changeRow M u p) v := by
  obtain ⟨a,b,c,_⟩ := Submission.private_change h.sub h.pk h.mx e i
  have z : M \ changeRow M u p ⊆ {u} := by
    intro w d
    obtain ⟨l,m⟩ := mem_sdiff.mp d
    exact mem_singleton.mpr (by_contra fun n => m (mem_insert_of_mem (mem_erase.mpr ⟨n,l⟩)))
  exact h.family.exactness _ a b c ((card_le_card z).trans (by simp))

theorem Opt.adjacent [Nonempty α] (h : Opt F M) (Y : Scene 4 F M) (a : u ∈ M) (b : v ∈ M)
    (n : u ≠ v) (t : Touch 4 (Y.P u) (Y.P v)) : Adj Y u v := by
  have x := mem_singles.mpr ⟨a,h.sits a⟩
  have y := mem_singles.mpr ⟨b,h.sits b⟩
  refine ⟨x,y,n,?_,t⟩
  have l := (Y.good _ x).1
  have z := h.shift a l
  obtain ⟨p,g⟩ := z v (mem_insert_of_mem (mem_erase.mpr ⟨n.symm,b⟩))
  have s := g.1
  have d := s.2.2.2 _ (mem_insert_self _ _) (private_ne_any b l).symm
  have f : Touch 4 u p := by
    by_contra ng
    have r : Private 4 F M v p := by
      refine ⟨s.1,fun i => ?_,s.2.2.1,?_⟩
      · by_cases eq : p = u
        · exact ng (eq.symm ▸ touch_self (h.frame.rep_size a))
        exact s.2.1 (mem_insert_of_mem (mem_erase.mpr ⟨eq,i⟩))
      intro w hw nw
      by_cases eq : w = u
      · exact eq.symm ▸ flip (not_touch.mp ng)
      exact s.2.2.2 _ (mem_insert_of_mem (mem_erase.mpr ⟨eq,hw⟩)) nw
    rw [(Y.good _ y).2 _ r] at d
    exact disjoint_tests (rev t) d
  exact (common (h.family.size _ s.1) f s.2.2.1 (h.pk _ a _ b n)).1

end PrivateCover.Full.Unique
