module

public import UniqueFaces
import all PrivateDirections

/-! The pair-extension certificates control arbitrary packings and permit ordering any chosen representative last. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Equality
open Finset Submission PrivateReplacements.Sharp
open scoped Classical
set_option autoImplicit false

variable {F A B M N H : Finset (Finset (Fin 7))} {s t u v w p q : Finset (Fin 7)}
  {L : List (BitVec 7)} {x y z a b c d : BitVec 7}


structure Certified (L : List (BitVec 7)) : Prop where
  nodup : L.Nodup
  size : ∀ x ∈ L, x.cpop = 4#7
  good : Good L
  witness : ∃ a b c, pack₃ L a b c
  lower : ∀ T, Covers T L → 5 ≤ T.length

def trio (x y z : BitVec 7) := ({unpack x,unpack y,unpack z} : Finset (Finset (Fin 7)))

theorem Certified.four (g : Certified L) (i : u ∈ family L) : #u = 4 := by
  obtain ⟨x,j,rfl⟩ := mem_family.mp i
  rw [unpack_size,g.size _ j]
  decide

theorem Certified.packed (g : Certified L) (p : pack₃ L x y z) :
    trio x y z ⊆ family L ∧ packing 4 (trio x y z) ∧ #(trio x y z) = 3 := by
  obtain ⟨i,j,k,a,b,c⟩ := p
  have x' := unpack_family.mpr i
  have y' := unpack_family.mpr j
  have z' := unpack_family.mpr k
  have f : Avoid 4 (unpack x) (unpack y) := pack_avoid.mp a
  have l : Avoid 4 (unpack x) (unpack z) := pack_avoid.mp b
  have m : Avoid 4 (unpack y) (unpack z) := pack_avoid.mp c
  refine ⟨Full.sub_triple x' y' z',?_,Full.three_size
    (avoids_ne (g.four x') f) (avoids_ne (g.four x') l) (avoids_ne (g.four y') m)⟩
  have h := flip f
  have q := flip l
  have r := flip m
  intro u e v d n
  change Avoid 4 u v
  simp only [trio,mem_insert,mem_singleton] at e d
  rcases e with rfl | rfl | rfl <;> rcases d with rfl | rfl | rfl <;>
    first | assumption | exact False.elim (n rfl)

theorem Certified.locate (g : Certified L) (s : N ⊆ family L) (k : packing 4 N)
    (l : 3 ≤ #N) (i : u ∈ N) :
    ∃ x y z, pack₃ L x y z ∧ N = trio x y z ∧ u = unpack z := by
  have h := card_erase_add_one i
  obtain ⟨v,j⟩ := card_pos.mp (by omega : 0 < #(N.erase u))
  have b := card_erase_add_one j
  obtain ⟨w,r⟩ := card_pos.mp (by omega : 0 < #((N.erase u).erase v))
  obtain ⟨a,j'⟩ := mem_erase.mp j
  obtain ⟨f,r'⟩ := mem_erase.mp r
  obtain ⟨e,r''⟩ := mem_erase.mp r'
  obtain ⟨x,hx,rfl⟩ := mem_family.mp (s r'')
  obtain ⟨y,hy,rfl⟩ := mem_family.mp (s j')
  obtain ⟨z,hz,rfl⟩ := mem_family.mp (s i)
  have p : pack₃ L x y z := ⟨hx,hy,hz,
    pack_avoid.mpr (k _ r'' _ j' f),pack_avoid.mpr (k _ r'' _ i e),
    pack_avoid.mpr (k _ j' _ i a)⟩
  refine ⟨x,y,z,p,Subset.antisymm ?_ (Full.sub_triple r'' j' i),rfl⟩
  intro t m
  obtain ⟨w,hw,rfl⟩ := mem_family.mp (s m)
  by_contra ng
  simp only [trio,mem_insert,mem_singleton,not_or] at ng
  have tt := no_fourth g.good p hw
    (pack_avoid.mpr (k _ r'' _ m (Ne.symm ng.1))) (pack_avoid.mpr (k _ j' _ m (Ne.symm ng.2.1)))
  have u' := pack_avoid.mpr (k _ i _ m (Ne.symm ng.2.2))
  rw [tt] at u'
  contradiction

theorem Certified.maximum (g : Certified L) (s : N ⊆ family L) (k : packing 4 N) :
    #N ≤ 3 := by
  by_cases n : 3 ≤ #N
  · obtain ⟨u,i⟩ := card_pos.mp (by omega : 0 < #N)
    obtain ⟨x,y,z,p,rfl,_⟩ := g.locate s k n i
    exact (g.packed p).2.2.le
  omega

end PrivateCover.Equality
