module

public import UniqueMixed
import all PrivateDirections

/-! Classification by the contact relation. We peel closed pieces, with mixed centres first. -/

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


def Closed (Y : Scene 4 F M) (I : Finset (Row α)) :=
  ∀ u ∈ I, ∀ v, Adj Y u v → v ∈ I

def CliqueB (Y : Scene 4 F M) (I : Finset (Row α)) :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → TypeB Y u v

inductive Shape4 (Y : Scene 4 F M) : Finset (Row α) → Prop
  | one {u : Row α} (a : u ∈ M) : Shape4 Y {u}
  | pairA {u v : Row α} (x : TypeA Y u v) : Shape4 Y {u,v}
  | pairB {u v : Row α} (y : TypeB Y u v) : Shape4 Y {u,v}
  | path {u v w : Row α} (x : TypeA Y u v) (y : TypeB Y u w) : Shape4 Y {u,v,w}
  | tri {u v w : Row α} (x : TypeA Y u v) (y : TypeA Y u w) (n : v ≠ w) : Shape4 Y {u,v,w}
  | many {I : Finset (Row α)} (n : 3 ≤ #I) (e : CliqueB Y I) : Shape4 Y I

theorem path_closed (o : Opt F M) (x : TypeA Y u v) (y : TypeB Y u w) :
    Closed Y {u,v,w} := by
  intro z a p e
  simp only [mem_insert,mem_singleton] at a ⊢
  rcases a with rfl | rfl | rfl
  · exact .inr (e.kind.imp (unique_A o x y) (unique_B o x y))
  · exact .inl (mixed_left o x y e)
  exact .inl (mixed_right o x y e)

def star (Y : Scene 4 F M) (u : Row α) := insert u (M.filter (Adj Y u))

omit [Nonempty α] in
theorem mem_star : v ∈ star Y u ↔ v = u ∨ Adj Y u v := by
  simp only [star,mem_insert,mem_filter]
  exact or_congr_right  ⟨And.right,fun a => ⟨a.v_mem,a⟩⟩

def Pure (Y : Scene 4 F M) (I : Finset (Row α)) :=
  ∀ i ∈ I, ∀ v w, TypeA Y i v → TypeB Y i w → False

theorem star_closed (o : Opt F M) (k : Closed Y I) (a : u ∈ I) (j : Pure Y I) :
    Closed Y (star Y u) := by
  intro v b w c
  rw [mem_star] at b ⊢
  rcases b with rfl | d
  · exact .inr c
  by_cases e : w = u
  · exact .inl e
  have i := k _ a _ d
  right
  rcases d.swap.kind with x | x <;> rcases c.kind with z | z
  · exact (double_A o x z (Ne.symm e)).1
  · exact False.elim (j _ i _ _ x z)
  · exact False.elim (j _ i _ _ z x)
  exact (double_B o x z (Ne.symm e)).1.1

theorem star_shape_A (x : TypeA Y u v) (p : Pure Y I) (a : u ∈ I) :
    Shape4 Y (star Y u) := by
  have f : ∀ w, Adj Y u w → TypeA Y u w :=
    fun w e => e.kind.resolve_right (p _ a _ _ x)
  by_cases n : ∃ w, TypeA Y u w ∧ v ≠ w
  · obtain ⟨w,y,n⟩ := n
    have e : star Y u = {u,v,w} := by
      ext z
      simp only [mem_star,mem_insert,mem_singleton]
      exact or_congr_right
        ⟨fun g => no_third_A x y n (f _ g),fun g => g.elim (fun h => h.symm ▸ x.1)
          (fun h => h.symm ▸ y.1)⟩
    rw [e]
    exact .tri x y n
  have e : star Y u = {u,v} := by
    ext z
    simp only [mem_star,mem_insert,mem_singleton]
    exact or_congr_right
      ⟨fun g => by_contra fun ng => n ⟨z,f _ g,Ne.symm ng⟩,fun h => h.symm ▸ x.1⟩
  rw [e]
  exact .pairA x

theorem star_shape (o : Opt F M) (a : u ∈ I) (s : I ⊆ M) (l : Pure Y I) :
    Shape4 Y (star Y u) := by
  by_cases g : ∃ v, TypeA Y u v
  · obtain ⟨v,x⟩ := g
    exact star_shape_A x l a
  have f : ∀ w, Adj Y u w → TypeB Y u w :=
    fun w e => e.kind.resolve_left (fun x => g ⟨w,x⟩)
  have c : CliqueB Y (star Y u) := by
    intro v hv w hw n
    rcases mem_star.mp hv with rfl | x <;> rcases mem_star.mp hw with rfl | y
    · exact False.elim (n rfl)
    · exact f _ y
    · exact (f _ x).symm
    exact (double_B o (f _ x) (f _ y) n).1
  have i : u ∈ star Y u := mem_insert_self _ _
  have j := card_pos.mpr (show (star Y u).Nonempty from ⟨_,i⟩)
  by_cases two : #(star Y u) = 2
  · obtain ⟨v,w,n,e⟩ := card_eq_two.mp two
    rw [e] at c ⊢
    exact .pairB (c v (by simp) w (by simp) n)
  by_cases one : #(star Y u) = 1
  · obtain ⟨v,e⟩ := card_eq_one.mp one
    have z := mem_singleton.mp (show u ∈ ({v} : Finset (Row α)) from e ▸ i)
    rw [e,←z]
    exact .one (s a)
  exact .many (by omega) c

theorem piece (o : Opt F M) (s : I ⊆ M) (k : Closed Y I) (a : I.Nonempty) :
    ∃ C ⊆ I, C.Nonempty ∧ Closed Y C ∧ Shape4 Y C := by
  by_cases n : Pure Y I
  · obtain ⟨u,i⟩ := a
    refine ⟨star Y u,?_,⟨u,mem_insert_self _ _⟩,star_closed o k i n,star_shape o i s n⟩
    intro v b
    exact (mem_star.mp b).elim (fun j => j.symm ▸ i) (k _ i v)
  unfold Pure at n
  push Not at n
  obtain ⟨u,i,v,w,x,y,_⟩ := n
  exact ⟨{u,v,w},sub_triple i (k _ i v x.1) (k _ i w y.1),
    ⟨u,mem_insert_self _ _⟩,path_closed o x y,.path x y⟩

end PrivateCover.Full.Unique
