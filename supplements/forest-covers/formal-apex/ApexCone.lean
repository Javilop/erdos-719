module

public import ApexGraph

/-! Lifting matchings through one point. Every packed pair away from the centre is paid. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions.Forests.ApexProof
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F G D A B T J R Q M P E L U : Family α}
  {W X Y Z C H I K V S t u p q r s : Row α}
  {a b c d e f g h i j k l x y z v w a' b' c' x' y' : α} {m n : ℕ}


def cone (x : α) (J : Family α) := J.image (insert x)

def spokes (x : α) (C : Row α) := C.image (fun y => ({x,y} : Row α))

theorem mem_cone : t ∈ cone x J ↔ ∃ p ∈ J, insert x p = t := mem_image

theorem mem_spokes : t ∈ spokes x C ↔ ∃ y ∈ C, ({x,y} : Row α) = t := mem_image

theorem mem_point_link : t ∈ link F {x} ↔ x ∉ t ∧ insert x t ∈ F := by
  constructor
  · intro l
    obtain ⟨u,i,a,rfl⟩ := mem_link.mp l
    exact ⟨fun p => (mem_sdiff.mp p).2 (mem_singleton_self _),by
      rw [sdiff_singleton_eq_erase,insert_erase (singleton_subset_iff.mp a)];exact i⟩
  rintro ⟨m,n⟩
  have v := link_row n (singleton_subset_iff.mpr (mem_insert_self _ _))
  rwa [sdiff_singleton_eq_erase,erase_insert m] at v

theorem point_link_sets (o : Sets 3 F) (x : α) : Sets 2 (link F {x}) := by
  intro t i
  obtain ⟨m,n⟩ := mem_point_link.mp i
  have b := o _ n
  rw [card_insert_of_notMem m] at b
  omega

theorem point_link_away (F : Family α) (x : α) : x ∉ ground (link F {x}) := by
  intro h
  obtain ⟨_,i,j⟩ := mem_ground.mp h
  exact (mem_point_link.mp i).1 j

theorem point_link_active (h : x ∈ ground F) : (link F {x}).Nonempty := by
  obtain ⟨_,i,j⟩ := mem_ground.mp h
  exact link_nonempty i (singleton_subset_iff.mpr j)

theorem cone_size (a : J ⊆ link F {x}) : #(cone x J) = #J := by
  apply card_image_of_injOn
  intro t i u j e
  have q := congrArg (fun r : Row α => r.erase x) e
  change (insert x t).erase x = (insert x u).erase x at q
  rwa [erase_insert (mem_point_link.mp (a i)).1,erase_insert (mem_point_link.mp (a j)).1] at q

theorem cone_under (a : J ⊆ link F {x}) : cone x J ⊆ F := by
  intro t m
  obtain ⟨_,i,rfl⟩ := mem_cone.mp m
  exact (mem_point_link.mp (a i)).2

theorem Matching.cone_rows (p : Matching J) (x : α) : SeparatedRows 2 (cone x J) := by
  intro t m u l n
  obtain ⟨r,i,rfl⟩ := mem_cone.mp m
  obtain ⟨s,j,rfl⟩ := mem_cone.mp l
  have b : r ≠ s := fun e => n (e ▸ rfl)
  have q : insert x r ∩ insert x s ⊆ ({x} : Row α) := by
    intro y h
    obtain ⟨v,w⟩ := mem_inter.mp h
    by_cases c : y = x
    · exact mem_singleton.mpr c
    exact False.elim (disjoint_left.mp (p r i s j b)
      ((mem_insert.mp v).resolve_left c) ((mem_insert.mp w).resolve_left c))
  exact lt_of_le_of_lt (card_le_card q) (by rw [card_singleton];decide)

theorem covered_outside (o : Sets 2 J) (n : x ∉ t)
    (h : Neighbour 2 (cone x J) t) : Hits J t := by
  obtain ⟨_,m,d⟩ := h
  obtain ⟨p,i,rfl⟩ := mem_cone.mp m
  have l : t ∩ insert x p ⊆ p := fun _ j => (mem_insert.mp (mem_inter.mp j).2).resolve_left
    (fun e => n (e ▸ (mem_inter.mp j).1))
  have b := eq_of_subset_of_card_le l ((o _ i).le.trans d)
  exact ⟨p,i,b ▸ inter_subset_left⟩

theorem covered_inside (h : Neighbour 2 (cone x J) (insert x t)) :
    Meet (ground J) t := by
  obtain ⟨_,m,d⟩ := h
  obtain ⟨p,i,rfl⟩ := mem_cone.mp m
  obtain ⟨y,l,n⟩ := exists_mem_ne d x
  obtain ⟨a,b⟩ := mem_inter.mp l
  exact ⟨y,in_ground i ((mem_insert.mp b).resolve_left n),(mem_insert.mp a).resolve_left n⟩

theorem spoke_hit (h : Meet C t) (x : α) : Hits (spokes x C) (insert x t) := by
  obtain ⟨y,m,i⟩ := h
  exact ⟨_,mem_spokes.mpr ⟨_,m,rfl⟩,insert_subset_insert x (singleton_subset_iff.mpr i)⟩

theorem spoke_size (n : x ∉ C) : Sets 2 (spokes x C) := by
  intro _ m
  obtain ⟨y,i,rfl⟩ := mem_spokes.mp m
  exact card_pair_eq_two_iff.mpr fun e => n (e ▸ i)

end Representatives.Positions.Forests.ApexProof
