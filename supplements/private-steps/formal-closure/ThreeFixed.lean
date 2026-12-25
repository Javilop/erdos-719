module

public import ThreeLines
import all PrivateDirections

/-! The fixed purchases and their exact consequences. A position seeing an unpaid face has an available row. A uniquely determined available row forces a single. -/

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

structure Fixed (Y : Scene 3 F M) (A : Finset (Row α)) : Prop where
  faces : Faces 3 A
  bound : #A + #(singles 3 F M) ≤ #M * 2
  paid : ∀ u ∈ rich 3 F M, RichPaid 3 F M u A
  base : ∀ u ∈ singles 3 F M, Y.base u ∈ A

theorem fixed_exists (Y : Scene 3 F M) : ∃ A, Fixed Y A := by
  obtain ⟨B,h⟩ := Y.frame.rich_cover
  let C := (singles 3 F M).image Y.base
  refine ⟨B ∪ C,faces_union h.faces ?_,?_,fun u e => (h.paid _ e).more subset_union_left,
    fun u e => mem_union_right _ (mem_image_of_mem _ e)⟩
  · intro x hx
    obtain ⟨u,i,rfl⟩ := mem_image.mp hx
    rw [Y.base_size i]
  have c : #(rich 3 F M) + #(singles 3 F M) = #M :=
    card_sdiff_add_card_eq_card (filter_subset _ M)
  have f := card_union_le B C
  have b := h.bound
  have r : #C ≤ #(singles 3 F M) := card_image_le
  omega

def Owed (Y : Scene 3 F M) (A : Finset (Row α)) (u : Row α) :=
  inside Y u ∈ F ∧ ¬Hits A (inside Y u)

def NoA (Y : Scene 3 F M) (u : Row α) := ¬ ∃ v, TypeA Y u v

def External (Y : Scene 3 F M) (A : Finset (Row α)) (u : Row α) :=
  NoA Y u ∧ Owed Y A u

def Gap (F M A : Finset (Row α)) (t u : Row α) :=
  Target F M t ∧ ¬ Hits A t ∧ Own 3 M t u

def Ready (F M : Finset (Row α)) (t u p : Row α) :=
  Private 3 F M u p ∧ gone u p ≠ gone u t

theorem Fixed.all (L : Fixed Y A) (m : u ∈ M) : Hits A u := by
  by_cases s : Sits 3 F M u
  · exact ⟨_,L.base _ (mem_singles.mpr ⟨m,s⟩),erase_subset _ _⟩
  exact (L.paid _ (mem_rich.mpr ⟨m,s⟩)).rep

theorem Fixed.ready (L : Fixed Y A) (e : Gap F M A t u) : ∃ p, Ready F M t u p := by
  obtain ⟨ht,miss,oi⟩ := e
  by_cases s : Sits 3 F M u
  · have x := mem_singles.mpr ⟨oi.1,s⟩
    refine ⟨_,(Y.good _ x).1,fun g => miss ((Y.frame.moveTarget ht oi).reverse.hit ?_)⟩
    rw [←g];exact L.base u x
  have g := (L.paid _ (mem_rich.mpr ⟨oi.1,s⟩)).supply _ ht oi miss
  have x : ∃ p, Candidate 3 F M t u p :=
    g.elim (fun ⟨_,v,_⟩ => ⟨_,v⟩) (fun ⟨_,_,v,_⟩ => ⟨_,v⟩)
  obtain ⟨p,h,b⟩ := x
  exact ⟨_,h,fun g => disjoint_tests ((Y.frame.near_slot ht oi h).mpr (.inl g)) b⟩

theorem Fixed.identify (L : Fixed Y A) (e : Gap F M A t u)
    (f : ∀ q, Ready F M t u q → q = p) : u ∈ singles 3 F M ∧ Y.P u = p := by
  obtain ⟨q,h⟩ := L.ready e
  obtain rfl := f q h
  obtain ⟨ht,miss,oi⟩ := e
  have s : Sits 3 F M u := by
    by_contra ng
    have extra : ∃ r, Private 3 F M u r ∧ r ≠ q := by
      by_contra x
      exact ng ⟨_,h.1,fun v j => by_contra fun n => x ⟨v,j,n⟩⟩
    obtain ⟨r,j,n⟩ := extra
    have d {r} (x : Private 3 F M u r) (y : r ≠ q) : gone u r = gone u t :=
      by_contra fun a => y (f r ⟨x,a⟩)
    have a := d j n
    have only (z) (x : Private 3 F M u z) : z = r ∨ z = q := by
      by_cases b : z = q
      · exact .inr b
      have m := d x b
      have j1 := (Y.frame.matching oi.1 x h.1).resolve_left (fun g => h.2 (g.symm.trans m))
      have j2 := (Y.frame.matching oi.1 j h.1).resolve_left (fun g => h.2 (g.symm.trans a))
      exact .inl (Y.frame.slot_eq oi.1 x j false (m.trans a.symm) (j1.trans j2.symm))
    have z := (L.paid _ (mem_rich.mpr ⟨oi.1,ng⟩)).marked rfl _ _ j h.1 n only
    rw [a] at z
    exact miss ((Y.frame.moveTarget ht oi).reverse.hit z)
  have b := mem_singles.mpr ⟨oi.1,s⟩
  exact ⟨b,((Y.good _ b).2 _ h.1).symm⟩

theorem pay_cover (x : u ∈ singles 3 F M) (h : Target F M t) (oi : Own 3 M t u)
    (p : Y.base u ∈ A) (q : home Y u ∈ A ∨ pay Y u ∈ A)
    (r : inside Y u = t → Hits A t) (e : Touch 3 (Y.P u) t) : Hits A t := by
  have m := (Y.frame.moveTarget h oi).reverse
  rcases (Y.frame.near_slot h oi (Y.good _ x).1).mp e with f | f
  · exact m.hit (by rw [←f];exact p)
  have g : Y.tip u = gone t u := f
  by_cases d : Y.drop u = gone u t
  · exact m.hit (by rw [←d];exact p)
  have w := m.keep (Y.move x).lost.1 d
  have i : Y.tip u ∈ t := g.symm ▸ m.fresh.1
  rcases q with y | y
  · exact ⟨_,y,insert_subset w (singleton_subset_iff.mpr i)⟩
  by_cases a : chooseDir Y u = gone u t
  · exact m.hit (by rw [←a];exact y)
  have j := m.keep (Y.base_mem.mp (chosen_base Y x)).1 a
  have l : inside Y u ⊆ t :=
    insert_subset j (insert_subset w (singleton_subset_iff.mpr i))
  have b : #(inside Y u) = 3 := by
    obtain ⟨c,z⟩ := Ink.at_point x (chosen_base Y x)
    have m := z.clean
    unfold inside tri
    rw [card_insert_of_notMem (by simp [m.2.2.2.1,m.2.2.2.2.1]),pair_size m.2.2.2.2.2]
  exact r (eq_of_subset_of_card_le l (by rw [b,Y.frame.target_size h]))

end PrivateCover.Full.Three
