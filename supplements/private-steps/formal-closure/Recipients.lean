module

public import Partners
import all PrivateDirections

/-! A fully paid donor permits two omissions at each compatible double book. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

variable [Nonempty α]

omit [Nonempty α] in
theorem Book.close (x : Book k F M H d u) (h : Frame k F M)
    (s : #t = k) (p : t ⊆ H) (b : e ∈ H \ u) (l : e ∉ t) : Touch k u t := by
  have g : u ∪ t ⊆ H.erase e := by
    intro i hi
    rcases mem_union.mp hi with a | a
    · exact mem_erase.mpr ⟨fun z => (mem_sdiff.mp b).2 (z ▸ a),x.sub a⟩
    exact mem_erase.mpr ⟨fun z => l (z ▸ a),p a⟩
  have a := card_le_card g
  have c := card_erase_add_one (mem_sdiff.mp b).1
  have m := card_union_add_card_inter u t
  have k' := x.out_size h
  have su := h.rep_size x.mem
  unfold Touch
  omega

theorem Book.unpaid (x : Book k F M H d u) (y : Book k F M H d v) (h : Frame k F M)
    (ht : Target F M t) (oi : Own k M t u)
    (f : ¬Hits (buys u (u \ (H \ v))) t) (g : ¬Hits (allFaces v) t) :
    Supplies k F M t u := by
  have m := (h.moveTarget ht oi).reverse
  have b : gone u t ∈ H \ v := by_contra fun ng =>
    f (m.hit (buy_present (mem_sdiff.mpr ⟨m.lost.1,ng⟩)))
  have e : gone u t ≠ d := fun z => (mem_sdiff.mp b).2 (z.symm ▸ y.base)
  have no : gone t u ∉ H := by
    intro a
    apply g
    apply h.full y.mem
    apply y.close h (h.target_size ht) _ b m.lost.2
    exact fun _ l => (m.mem.mp l).elim (fun j => j.symm ▸ a) fun j => x.sub j.1
  have choice (i) (hi : i ∈ H \ u) : ∃ p, Candidate k F M t u p ∧ Move u p d i := by
    obtain ⟨p,hp,w⟩ := x.tip i hi
    exact ⟨p,⟨hp,not_touch.mp fun c => ((w.close_iff (h.private_size hp) m).mp c).elim
      e.symm (fun z => no (z ▸ (mem_sdiff.mp hi).1))⟩,w⟩
  obtain ⟨i,j,n,l⟩ := card_eq_two.mp x.size
  obtain ⟨p,a,c⟩ := choice i (by simp [l])
  obtain ⟨q,b,d⟩ := choice j (by simp [l])
  exact .inr ⟨_,_,a,b,fun e => n (c.reverse.gone_eq.symm.trans
    ((congrArg (fun z => gone z u) e).trans d.reverse.gone_eq))⟩

theorem Book.deletion (x : Book k F M H d u) (h : Frame k F M)
    (a : Private k F M u p) : gone u p = d := by
  obtain ⟨e,f,n,g⟩ := card_eq_two.mp x.size
  obtain ⟨_,j,m⟩ := x.tip e (by simp [g])
  obtain ⟨_,l,i⟩ := x.tip f (by simp [g])
  have b := h.shared (o := true) x.mem j l a (fun z =>
    n (m.reverse.gone_eq.symm.trans (z.trans i.reverse.gone_eq)))
  exact b.trans m.gone_eq

theorem Frame.discount (h : Frame k F M) (g : Donates k F M v u) :
    ∃ B, Faces k B ∧ #B ≤ k - 2 ∧ RichPaid k F M u (B ∪ allFaces v) := by
  obtain ⟨n,H,d,x,y⟩ := g
  have s := h.complement (x.out_size h) x.mem y.mem n.symm x.sub y.sub
  have cost := card_sdiff_add_card_eq_card s
  rw [h.rep_size x.mem,y.size] at cost
  have e : d ∈ u \ (H \ v) := mem_sdiff.mpr ⟨x.base,fun g => (mem_sdiff.mp g).2 y.base⟩
  refine ⟨buys u (u \ (H \ v)),buy_sub sdiff_subset (h.rep_size x.mem),
    card_image_le.trans (by omega),hit_mono (buy_rep ⟨_,e⟩) subset_union_left,?_,
    fun _ _ _ hp _ _ _ => mem_union_left _ (buy_present (by rwa [x.deletion h hp])),
    fun _ f => False.elim (f ⟨v,n,H,d,x,y⟩)⟩
  intro t ht oi miss
  exact x.unpaid y h ht oi (fun a => miss (hit_mono a subset_union_left))
    (fun b => miss (hit_mono b subset_union_right))

theorem Frame.donor (h : Frame k F M) (m : v ∈ M) : RichPaid k F M v (allFaces v) := by
  refine ⟨h.full m (touch_self (h.rep_size m)),fun _ _ oi miss => False.elim (miss (h.full m oi.2)),
    fun _ _ _ hp _ _ _ => mem_image_of_mem _ (h.movePrivate m hp).lost.1,?_⟩
  intro _ _
  obtain ⟨b,a⟩ := card_pos.mp (by have := h.rank; rw [h.rep_size m]; omega : 0 < #v)
  exact ⟨b,a,fun _ e _ => mem_image_of_mem _ e⟩

end PrivateCover.Full
