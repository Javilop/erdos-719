module

public import BadSets
import all StarRestriction
import all PrivateDirections

/-! The universal single-position hypothesis is inherited by every restriction. Every maximum packing supplies a scene. -/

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

structure Opt (F M : Finset (Row α)) : Prop where
  family : Uniform F
  sub : M ⊆ F
  pk : Packing 4 M
  mx : Maximum 4 F M

theorem Opt.sits (h : Opt F M) (hu : u ∈ M) : Sits 4 F M u :=
  h.family.exactness M h.sub h.pk h.mx u hu

theorem Opt.singles_eq (h : Opt F M) : singles 4 F M = M := by
  ext i
  exact mem_singles.trans ⟨And.left,fun x => ⟨x,h.sits x⟩⟩

theorem Opt.on_subset (h : Opt F M) (s : I ⊆ M) :
    Opt (remaining 4 F (M \ I)) I := by
  have size := h.family.size
  refine ⟨⟨fun _ a => size _ (mem_remaining.mp a).1,?_⟩,active h.sub h.pk s,
    packing_subset h.pk s,maximum_remaining size h.sub h.pk h.mx s⟩
  intro N a b c u e
  have ni := c _ (active h.sub h.pk s) (packing_subset h.pk s)
  have m := card_sdiff_add_card_eq_card s
  have z : Disjoint N (M \ I) := disjoint_left.mpr fun _ l => outside size (a l)
  have q : N ∪ (M \ I) ⊆ F :=
    union_subset (fun _ hz => (mem_remaining.mp (a hz)).1) (Subset.trans sdiff_subset h.sub)
  have f := restore b (packing_subset h.pk (sdiff_subset (s := M) (t := I))) a
  have bound : #M ≤ #(N ∪ (M \ I)) := by rw [card_union_of_disjoint z];omega
  obtain ⟨p,hp⟩ := h.family.exactness _ q f
    (fun _ xr r => (h.mx _ xr r).trans bound) u (mem_union_left _ e)
  exact ⟨p,by simpa only [Single,private_remaining size (outside size (a e))] using hp⟩

theorem Opt.frame (h : Opt F M) : Frame 4 F M := by
  have test : Tested 4 F M := by
    apply Submission.nearby_passes h.sub h.pk h.mx
    intro N a b c _ u e
    obtain ⟨p,j⟩ := h.family.exactness N a b c u e
    exact ⟨p,j.1⟩
  exact ⟨by decide,h.family.size,h.sub,h.pk,h.mx,test.1,testing h.family.size h.sub h.pk test⟩

theorem Opt.shift (h : Opt F M) (e : u ∈ M) (i : Private 4 F M u p) :
    Opt F (changeRow M u p) := by
  obtain ⟨a,b,c,_⟩ := Submission.private_change h.sub h.pk h.mx e i
  exact ⟨h.family,a,b,c⟩

theorem Opt.adjacent [Nonempty α] (h : Opt F M) (Y : Scene 4 F M) (a : u ∈ M) (b : v ∈ M)
    (n : u ≠ v) (t : Touch 4 (Y.P u) (Y.P v)) : Adj Y u v := by
  have x := mem_singles.mpr ⟨a,h.sits a⟩
  have y := mem_singles.mpr ⟨b,h.sits b⟩
  refine ⟨x,y,n,?_,t⟩
  have l := (Y.good _ x).1
  have z := h.shift a l
  obtain ⟨p,g⟩ := z.sits (u := v) (mem_insert_of_mem (mem_erase.mpr ⟨n.symm,b⟩))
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
