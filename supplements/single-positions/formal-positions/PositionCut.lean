module

public import PositionCycle

/-! An isolated two-way arc determines a cut into two pairs. Every point belongs to a private set or to one of the two pair intersections. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

theorem no_cross (o : Uniform A) (b : #A = 4) (p : #(plain A) ≤ 1) (f : ¬Good A)
    (m : t ∈ A) (l : u ∈ A) (h : v ∈ A) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (i : Arc A t u) (j : Arc A u t) (e : uses A x = {t,v}) : False := by
  by_cases q : (solo A t).Nonempty
  · exact f (arc_path o b l m h tu.symm uv tv j (arc_solo m q h tv e))
  by_cases r : (solo A v).Nonempty
  · exact f (arc_path o b h m l tv.symm uv.symm tu
      (arc_solo h r m tv.symm (e.trans (pair_comm _ _))) i)
  exact tv (card_le_one.mp p _ (mem_plain.mpr ⟨m,not_nonempty_iff_eq_empty.mp q⟩)
    _ (mem_plain.mpr ⟨h,not_nonempty_iff_eq_empty.mp r⟩))

theorem few_uses (a : A = {t,u,v,w}) (b : x ∉ t ∩ u) (d : x ∉ v ∩ w) :
    #(uses A x) ≤ 2 := by
  let L : Family α := if x ∈ t then {t} else {u}
  let R : Family α := if x ∈ v then {v} else {w}
  have s : uses A x ⊆ L ∪ R := by
    intro y i
    simp only [mem_uses,a,mem_insert,mem_singleton] at i
    simp only [mem_inter] at b d
    unfold L R
    split <;> split <;> simp only [mem_union,mem_singleton] <;> grind only
  have l : #L = 1 := by unfold L;split <;> simp
  have r : #R = 1 := by unfold R;split <;> simp
  exact (card_le_card s).trans ((card_union_le _ _).trans (by rw [l,r]))

theorem pair_split (a : A = {t,u,v,w}) (b : x ∉ t ∩ u) (d : x ∉ v ∩ w)
    (g : x ∈ ground A) (n : x ∉ uniquePts A) :
    uses A x = {t,v} ∨ uses A x = {t,w} ∨ uses A x = {u,v} ∨ uses A x = {u,w} := by
  have r := few_uses a b d
  have h := used g
  have e : #(uses A x) ≠ 1 := fun k => n (mem_unique.mpr ⟨g,k⟩)
  obtain ⟨y,z,j,l⟩ := card_eq_two.mp (show #(uses A x) = 2 by omega)
  obtain ⟨m,i⟩ := mem_uses.mp (show y ∈ uses A x by rw [l];simp)
  obtain ⟨k,q⟩ := mem_uses.mp (show z ∈ uses A x by rw [l];simp)
  rw [l]
  simp only [a,mem_insert,mem_singleton] at m k
  simp only [mem_inter] at b d
  have l' := pair_comm y z
  grind only

theorem private_cut (o : Uniform A) (d : Reduced A) (b : #A = 4)
    (a : #(plain A) + #(frequent A) ≤ 2) (f : ¬Good A) :
    ∃ t u v w, A = {t,u,v,w} ∧ #(t ∩ u) ≤ 2 ∧ #(v ∩ w) ≤ 2 ∧
      ground A ⊆ uniquePts A ∪ (t ∩ u) ∪ (v ∩ w) := by
  obtain ⟨t,m,r⟩ := private_row d b a
  obtain ⟨u,j,n,l,q⟩ := private_pair o d a m r
  have z := few_plain o d b a m r j n q f
  have e : ({t,u} : Family α) ⊆ A := insert_subset m (singleton_subset_iff.mpr j)
  have size : #(A \ {t,u}) = 2 := by rw [card_sdiff_of_subset e,b,card_pair_eq_two_iff.mpr n]
  obtain ⟨v,w,s,h⟩ := card_eq_two.mp size
  obtain ⟨k,p⟩ := mem_sdiff.mp (show v ∈ A \ {t,u} by rw [h];simp)
  obtain ⟨i,y⟩ := mem_sdiff.mp (show w ∈ A \ {t,u} by rw [h];simp)
  simp only [mem_insert,mem_singleton,not_or] at p y
  have g : A = {t,u,v,w} := by
    have := union_sdiff_of_subset e
    simpa only [h,insert_union,singleton_union] using this.symm
  refine ⟨t,u,v,w,g,o.apart _ m _ j n,o.apart _ k _ i s,?_⟩
  intro x c
  simp only [mem_union]
  by_contra ng
  have α₁ : x ∉ uniquePts A := fun u => ng (.inl (.inl u))
  have α₂ : x ∉ t ∩ u := fun u => ng (.inl (.inr u))
  have α₃ : x ∉ v ∩ w := fun u => ng (.inr u)
  rcases pair_split g α₂ α₃ c α₁ with e | e | e | e
  · exact no_cross o b z f m j k n (Ne.symm p.1) (Ne.symm p.2) l q e
  · exact no_cross o b z f m j i n (Ne.symm y.1) (Ne.symm y.2) l q e
  · exact no_cross o b z f j m k n.symm (Ne.symm p.2) (Ne.symm p.1) q l e
  exact no_cross o b z f j m i n.symm (Ne.symm y.2) (Ne.symm y.1) q l e

end Representatives.Positions
