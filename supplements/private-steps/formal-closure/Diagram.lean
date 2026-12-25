module

public import Ray
import all PrivateDirections

/-! Interfaces for specifying a checked diagram by moves on named points. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Finite
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g : α} {i j l m n o : ℕ}

variable {X : Chart α}

variable {L Q P R S U V W : List α} {Y Z : List ℕ}

omit [DecidableEq α] in
theorem Named.head (h : Named X (a :: L) Y) : Point X a (Y.getD 0 0) := by
  obtain ⟨_,_,p,_,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact p

omit [DecidableEq α] in
theorem Named.next (h : Named X (a :: b :: L) Y) : Point X b (Y.getD 1 0) := by
  obtain ⟨_,_,_,l,rfl⟩ := List.forall₂_cons_left_iff.mp h
  obtain ⟨_,_,p,_,rfl⟩ := List.forall₂_cons_left_iff.mp l
  exact p

omit [DecidableEq α] in
theorem Named.last (h : Named X (a :: b :: c :: L) Y) : Point X c (Y.getD 2 0) := by
  obtain ⟨_,_,_,l,rfl⟩ := List.forall₂_cons_left_iff.mp h
  obtain ⟨_,_,_,r,rfl⟩ := List.forall₂_cons_left_iff.mp l
  obtain ⟨_,_,p,_,rfl⟩ := List.forall₂_cons_left_iff.mp r
  exact p

theorem Says.single (x : Says X u i) (y : Says X p j) (a : u ∈ M)
    (b : Single k F M u p) : Correct k F M X ⟨i,[j]⟩ := by
  refine ⟨x.1,x.2.symm ▸ a,?_,?_⟩
  · intro l hl
    have e : l = j := List.mem_singleton.mp hl
    exact ⟨e.symm ▸ y.1,by dsimp only; rw [e,x.2,y.2];exact b.1⟩
  intro z g
  change Private k F M (X.val i) z at g
  rw [x.2] at g
  exact ⟨j,List.mem_cons_self,y.2.trans (b.2 _ g).symm⟩

theorem Says.double (x : Says X u i) (y : Says X p j) (z : Says X q l) (a : u ∈ M)
    (b : Private k F M u p) (c : Private k F M u q)
    (full : ∀ w, Private k F M u w → w = p ∨ w = q) : Correct k F M X ⟨i,[j,l]⟩ := by
  refine ⟨x.1,x.2.symm ▸ a,?_,?_⟩
  · intro o ho
    change o ∈ [j,l] at ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨y.1,by dsimp only; rw [x.2,y.2];exact b⟩
    exact ⟨z.1,by dsimp only; rw [x.2,z.2];exact c⟩
  intro w g
  change Private k F M (X.val i) w at g
  rw [x.2] at g
  rcases full _ g with d | d
  · exact ⟨j,List.mem_cons_self,y.2.trans d.symm⟩
  exact ⟨l,List.mem_cons_of_mem _ List.mem_cons_self,z.2.trans d.symm⟩

theorem Says.scope2 (x : Says X u i) (y : Says X v j) (z : Says X t l)
    (s : Scope k F M {u,v} t) : Known k F M X [i,j] l := by
  exact ⟨z.1,by rw [space_two,x.2,y.2,z.2];exact s⟩

theorem Says.scope3 (x : Says X u i) (y : Says X v j) (z : Says X w l)
    (d : Says X t m) (s : Scope k F M {u,v,w} t) : Known k F M X [i,j,l] m := by
  exact ⟨d.1,by rw [space_three,x.2,y.2,z.2,d.2];exact s⟩

def zoom (i j l m : ℕ) :=
  (inside i j l).flatMap fun y => (outside i j l m).map fun z => (y,z)

def batch (f : List ℕ → List ℕ → Tree → Bool) :
    List (List ℕ × List ℕ) → List Tree → Bool
  | [], [] => true
  | (a,b) :: l, t :: ts => f a b t && batch f l ts
  | _, _ => false

theorem batch_ok {f : List ℕ → List ℕ → Tree → Bool}
    {L : List (List ℕ × List ℕ)} {ts : List Tree}
    (j : batch f L ts = true) (b : (Y,Z) ∈ L) : ∃ t, f Y Z t = true := by
  induction L generalizing ts with
  | nil => exact False.elim (List.not_mem_nil b)
  | cons p l ih =>
    cases ts with
    | nil => simp [batch] at j
    | cons t ts =>
      obtain ⟨w,z⟩ := p
      rw [batch,Bool.and_eq_true] at j
      rcases List.mem_cons.mp b with e | e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨t,j.1⟩
      exact ih j.2 e

theorem zoom_ok {f : List ℕ → List ℕ → Tree → Bool} {ts : List Tree}
    (b : batch f (zoom i j l m) ts = true) (x : Y ∈ inside i j l) (y : Z ∈ outside i j l m) :
    ∃ t, f Y Z t = true :=
  batch_ok b (List.mem_flatMap.mpr ⟨_,x,List.mem_map.mpr ⟨_,y,rfl⟩⟩)

end PrivateCover.Full.Finite
