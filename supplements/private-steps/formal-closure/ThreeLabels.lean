module

public import ThreeRows
import all PrivateDirections

/-! Label a single by its base, omitted point and tip. -/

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

structure Ink (Y : Scene 3 F M) (u : Row α) (a b d e : α) : Prop where
  single : u ∈ singles 3 F M
  row : u = tri a b d
  alt : Y.P u = tri a b e

namespace Ink

omit [Nonempty α] in
theorem owner (z : Ink Y u a b d e) : u ∈ M := (mem_singles.mp z.single).1

omit [Nonempty α] in
theorem priv (z : Ink Y u a b d e) : Private 3 F M u (tri a b e) := by
  rw [←z.alt]
  exact (Y.good _ z.single).1

omit [Nonempty α] in
theorem clean (z : Ink Y u a b d e) :
    a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e := by
  obtain ⟨x,y,k⟩ := rep (Y.frame.rep_size z.owner) z.row
  obtain ⟨_,l,m⟩ := distinct (Y.frame.private_size z.priv)
  refine ⟨x,y,l,k,m,fun h => private_ne z.owner z.priv ?_⟩
  rw [←h]
  exact z.row

theorem drop (z : Ink Y u a b d e) : Y.drop u = d := by
  have g := Y.move z.single
  have p := z.clean
  exact (g.identify (i := d) (by rw [z.row];simp [tri])
    (by rw [z.alt,mem_tri];grind only)).symm

theorem tip (z : Ink Y u a b d e) : Y.tip u = e := by
  have p := z.clean
  exact ((Y.move z.single).reverse.identify (i := e) (by rw [z.alt];simp [tri])
    (by rw [z.row,mem_tri];grind only)).symm

theorem base (z : Ink Y u a b d e) : Y.base u = {a,b} := by
  rw [Scene.base,z.drop,z.row,rot]
  exact erase_left z.clean.2.1.symm z.clean.2.2.2.1.symm

omit [Nonempty α] in
theorem turn (z : Ink Y u a b d e) : Ink Y u b a d e :=
  ⟨z.single,z.row.trans (swap _ _ _),z.alt.trans (swap _ _ _)⟩

theorem make (h : u ∈ singles 3 F M) (f : Y.base u = {a,b}) :
    Ink Y u a b (Y.drop u) (Y.tip u) := by
  have p := Y.move h
  have z : insert (Y.drop u) (Y.base u) = u := insert_erase p.lost.1
  have g : Y.P u = insert (Y.tip u) (Y.base u) := p.build
  rw [f] at z g
  exact ⟨h,z.symm.trans (rot _ _ _).symm,g.trans (rot _ _ _).symm⟩

theorem at_point (h : u ∈ singles 3 F M) (i : b ∈ Y.base u) :
    ∃ a, Ink Y u a b (Y.drop u) (Y.tip u) := by
  have n : #((Y.base u).erase b) = 1 := by
    have g := Y.base_size h
    have f := card_erase_add_one i
    omega
  obtain ⟨a,s⟩ := card_eq_one.mp n
  exact ⟨a,make h (by rw [pair_comm,←s,insert_erase i])⟩

theorem match_base (z : Ink Y u a b d e) (w : Ink Y u g b i j) :
    a = g ∧ d = i ∧ e = j := by
  have x := z.clean
  have p : a ∈ ({g,b} : Row α) := by rw [←w.base,z.base];simp
  simp only [mem_insert,mem_singleton] at p
  exact ⟨p.resolve_right x.1,z.drop.symm.trans w.drop,z.tip.symm.trans w.tip⟩

end Ink

def chooseDir (Y : Scene 3 F M) (u : Row α) :=
  if (dirs Y u).Nonempty then pick (dirs Y u) else pick (Y.base u)

def home (Y : Scene 3 F M) (u : Row α) : Row α := {Y.drop u,Y.tip u}

def pay (Y : Scene 3 F M) (u : Row α) := u.erase (chooseDir Y u)

def inside (Y : Scene 3 F M) (u : Row α) := tri (chooseDir Y u) (Y.drop u) (Y.tip u)

theorem chosen_base (Y : Scene 3 F M) (x : u ∈ singles 3 F M) : chooseDir Y u ∈ Y.base u := by
  unfold chooseDir
  split
  next h => exact (mem_filter.mp (pick_mem h)).1
  exact pick_mem (card_pos.mp (by rw [Y.base_size x];decide))

theorem chosen_dir (h : a ∈ dirs Y u) : chooseDir Y u ∈ dirs Y u := by
  have n : (dirs Y u).Nonempty := ⟨a,h⟩
  rw [chooseDir,ite_eq_left n]
  exact pick_mem n

theorem home_cost (Y : Scene 3 F M) (x : u ∈ singles 3 F M) : #(home Y u) = 2 :=
  pair_size (fun e => (Y.move x).fresh.2 (e ▸ (Y.move x).lost.1))

theorem pay_cost (Y : Scene 3 F M) (x : u ∈ singles 3 F M) : #(pay Y u) = 2 := by
  have c := card_erase_add_one (Y.base_mem.mp (chosen_base Y x)).1
  have g := Y.frame.rep_size (mem_singles.mp x).1
  unfold pay
  omega

theorem Ink.home_eq (z : Ink Y u a b d e) : home Y u = {d,e} := by
  rw [home,z.drop,z.tip]

theorem Ink.pay_eq (z : Ink Y u a b d e) (x : chooseDir Y u = b) : pay Y u = {a,d} := by
  rw [pay,x,z.row,swap]
  exact erase_left z.clean.1.symm z.clean.2.2.2.1

theorem Ink.inside_eq (z : Ink Y u a b d e) (x : chooseDir Y u = b) :
    inside Y u = tri b d e := by rw [inside,x,z.drop,z.tip]

end PrivateCover.Full.Three
