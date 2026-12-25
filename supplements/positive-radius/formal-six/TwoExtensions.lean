module

public import UniqueFamily
import all PrivateDirections

/-! A codimension-one partial packing with a maximum completion has exactly two completions. -/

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


def Extends (F I : Finset (Row α)) (p : Row α) :=
  p ∈ F ∧ ∀ u ∈ I, Avoid 4 p u

theorem Extends.out (x : Extends F I p) (h : ∀ u ∈ F, #u = 4) : p ∉ I :=
  fun i => avoids_ne (h _ x.1) (x.2 _ i) rfl

theorem Extends.packed (x : Extends F I p) (s : Packing 4 I) :
    Packing 4 (insert p I) := by
  intro u a v b n
  rcases mem_insert.mp a with rfl | i <;> rcases mem_insert.mp b with rfl | j
  · exact False.elim (n rfl)
  · exact x.2 _ j
  · exact flip (x.2 _ i)
  exact s _ i _ j n

theorem Extends.singleton (x : Extends F I u) (h : Uniform F) (s : I ⊆ F)
    (b : Packing 4 I) (mx : ∀ R ⊆ F, Packing 4 R → #R ≤ #I + 1) :
    ∃ p, p ≠ u ∧ Extends F I p ∧ ∀ q, q ≠ u → Extends F I q → q = p := by
  have a : Opt F (insert u I) := ⟨h.bounded _,insert_subset x.1 s,x.packed b,
    fun _ e p => by rw [card_insert_of_notMem (x.out h.size)];exact mx _ e p⟩
  obtain ⟨p,z⟩ := a.sits (u := u) (mem_insert_self _ _)
  have f := z.1
  refine ⟨p,fun l => f.2.1 (mem_insert.mpr (.inl l)),
    ⟨f.1,fun v j => f.2.2.2 _ (mem_insert_of_mem j) (fun d => x.out h.size (d ▸ j))⟩,?_⟩
  intro q d c
  apply z.2
  have n : q ∉ insert u I := fun i => (mem_insert.mp i).elim d (c.out h.size)
  have l : ∀ v ∈ insert u I, v ≠ u → Avoid 4 q v :=
    fun v hv h' => c.2 v ((mem_insert.mp hv).resolve_left h')
  refine ⟨c.1,n,?_,l⟩
  by_contra ng
  have e : Extends F (insert u I) q := by
    refine ⟨c.1,fun v hv => ?_⟩
    by_cases g : v = u
    · exact g.symm ▸ flip (not_touch.mp ng)
    exact l _ hv g
  have bad := a.mx _ (insert_subset c.1 a.sub) (e.packed a.pk)
  rw [card_insert_of_notMem n] at bad
  omega

theorem maximum_owns (size : ∀ u ∈ F, #u = 4) (mx : Maximum 4 F M) (sub : M ⊆ F) (pk : Packing 4 M) (a : p ∈ F) : ∃ u ∈ M, Touch 4 u p := by
  by_contra ng
  have e : Extends F M p :=
    ⟨a,fun u i => flip (not_touch.mp (fun r => ng ⟨_,i,r⟩))⟩
  have b := mx _ (insert_subset a sub) (e.packed pk)
  rw [card_insert_of_notMem (e.out size)] at b
  omega

theorem Opt.owns (h : Opt F M) (a : p ∈ F) : ∃ u ∈ M, Touch 4 u p :=
  maximum_owns h.family.size h.mx h.sub h.pk a

end PrivateCover.Full.Unique
