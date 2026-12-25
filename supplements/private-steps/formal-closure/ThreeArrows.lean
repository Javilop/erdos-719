module

public import ThreeLabels
import all PrivateDirections

/-! A edges form a matching. A pair, a designated single and a pending B pair each determine a unique direction at the endpoint in question. -/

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

theorem matchA (x : TypeA Y u v) (y : TypeA Y u w) : v = w :=
  x.tip_inj y (unique (Y.base_size x.1.left) x.1.in_base x.in_base y.in_base
    x.1.diff.symm (y.distinct x).symm)

theorem agree (x : TypeA Y u v) (y : TypeB Y u w) : Y.lost u w = Y.tip v := by
  by_contra ng
  exact (x.diff_mixed y ng).1 (unique (Y.base_size x.1.left) x.in_base
    y.1.in_base x.1.in_base (Ne.symm ng) x.1.diff)

theorem book_only (r' : Ticket Y t v) : r'.book = true := by
  by_contra ng
  have b : r'.book = false := Bool.eq_false_iff.mpr ng
  have m : gone v t ≠ r'.middle := fun e => r'.main.lost.2 (e.symm ▸ r'.centre_move.lost.1)
  have f : gone v t ≠ r'.cut := fun e => r'.main.lost.2 (e.symm ▸ r'.last_move.lost.1)
  exact r'.inner_diff (unique (Y.base_size r'.single) r'.direction_base r'.middle_base
    (r'.cut_base b) m f)

theorem no_A (r' : Ticket Y t v) (x : TypeA Y v w) : False := by
  have h := (r'.at_A x).1
  rw [book_only r'] at h
  contradiction

theorem chooseA (x : TypeA Y u v) : chooseDir Y u = Y.tip v := by
  rcases mem_dirs.mp (chosen_dir x.direction) with
    ⟨_,y,e⟩ | ⟨_,y,e⟩ | ⟨_,y,_⟩
  · rw [e,matchA y x]
  · exact e.trans (agree x y)
  exact False.elim (no_A (Classical.choice (y.ticket Y)) x)

theorem chooseSpecial (s : Special 3 F M t u) : chooseDir Y u = gone u t := by
  obtain ⟨g⟩ := s.ticket Y
  have d : gone u t ∈ dirs Y u := mem_dirs.mpr (.inr (.inr ⟨_,s,rfl⟩))
  rcases mem_dirs.mp (chosen_dir d) with
    ⟨_,y,_⟩ | ⟨_,y,e⟩ | ⟨_,y,e⟩
  · exact False.elim (no_A g y)
  · exact e.trans (g.at_B y)
  exact e.trans (y.same_direction s)

def Need (Y : Scene 3 F M) (A : Finset (Row α)) (t u v : Row α) :=
  ¬Hits A t ∧ ∃ P, Pending Y t P ∧ Clash 3 M t P u v

namespace Need

theorem turn (x : Need Y A t u v) : Need Y A t v u := by
  obtain ⟨m,P,g,c⟩ := x
  exact ⟨m,P,g,c.swap⟩

theorem line (x : Need Y A t u v) : TypeB Y u v ∧ Move u t (Y.lost u v) (Y.drop v) := by
  obtain ⟨_,_,g,c⟩ := x
  exact g.named c

theorem edge (x : Need Y A t u v) : TypeB Y u v := x.line.1

theorem target (x : Need Y A t u v) : Target F M t := by
  obtain ⟨_,_,g,_⟩ := x
  exact g.target

theorem own (x : Need Y A t u v) : Own 3 M t u := by
  obtain ⟨_,_,_,c⟩ := x
  exact c.1

theorem noA (x : Need Y A t u v) (z : TypeA Y u w) (a : Own 3 M t w) : False := by
  obtain ⟨_,P,g,c⟩ := x
  have h : Clash 3 M t P u w := ⟨c.1,a,z.1.ne,by
    rw [g.chosen c.1 z.1.left,g.chosen a z.1.right];exact z.1.touch⟩
  exact z.tips (g.named h).1.2

theorem chooseB (x : Need Y A t u v) : chooseDir Y u = Y.lost u v := by
  have h := x.line.2
  rcases mem_dirs.mp (chosen_dir x.edge.direction) with
    ⟨_,y,e⟩ | ⟨_,y,e⟩ | ⟨_,y,e⟩
  · exact e.trans (agree y x.edge).symm
  · obtain ⟨_,P,g,c⟩ := x
    let D' : Duo Y t P := ⟨u,v,g,c⟩
    exact e.trans ((D'.only_three rfl y).trans h.gone_eq)
  exact e.trans ((Classical.choice (y.ticket Y)).at_B x.edge).symm

theorem paid (x : Need Y A t u v) (z : pay Y u ∈ B) : Hits B t :=
  x.line.2.hit (by rwa [pay,x.chooseB] at z)

end Need

theorem inside_pair (x : TypeA Y u v) : inside Y u = inside Y v := by
  rw [inside,inside,chooseA x,chooseA x.symm,x.2]
  ext
  simp only [mem_tri]
  grind only

theorem a_paid (x : Request 3 F M t u v true) (z : pay Y u ∈ B) : Hits B t := by
  obtain ⟨e,g⟩ := x.formA Y
  exact g.hit (by rwa [pay,chooseA e] at z)

theorem special_paid (s : Special 3 F M t u) (z : pay Y u ∈ B) : Hits B t :=
  (Classical.choice (s.ticket Y)).main.hit (by rwa [pay,chooseSpecial s] at z)

end PrivateCover.Full.Three
