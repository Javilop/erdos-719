module

public import Overlay
import all PrivateDirections

/-! A coordinate assignment for two diagrams sharing a distinguished row and one private option. -/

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

structure Roles (u : Row α) (d b : α) (first second : List α) : Prop where
  left : first.Nodup
  right : second.Nodup
  inside : ∀ a ∈ first, a ∈ u ∧ a ≠ d
  outside : ∀ a ∈ second, a ∉ u ∧ a ≠ b

def front (d b : α) (Q R : List α) := [d,b] ++ Q ++ R

def inside (i j l : ℕ) := overlays (2+i+j) (sequence 2 i) l

def outside (i j l m : ℕ) := overlays (2+i+j+l) (sequence (2+i) j) m

def mainMask (i : ℕ) (Y : List ℕ) := mask (1 :: (sequence 2 i ++ Y))

structure Placed (X : Chart α) (u : Row α) (d b : α) (Q R U V : List α) (Y Z : List ℕ) : Prop where
  rep : Says X u (mainMask Q.length Y)
  drop : Point X d 1
  tip : Point X b 2
  left : Named X Q (sequence 2 Q.length)
  right : Named X R (sequence (2+Q.length) R.length)
  otherLeft : Named X U Y
  otherRight : Named X V Z

omit [DecidableEq α] in
theorem Roles.unique (r : Roles u d b Q R) (a : d ∈ u) (f : b ∉ u) :
    (front d b Q R).Nodup := by
  have e : d ≠ b := fun i => f (i ▸ a)
  have bd : b ∉ Q := fun g => f (r.inside _ g).1
  have dd : d ∉ Q := fun g => (r.inside _ g).2 rfl
  have l : ([d,b] ++ Q).Nodup := by simp [e,bd,dd,r.left]
  apply List.nodup_append.mpr
  refine ⟨l,r.right,?_⟩
  intro i hi j hj eq
  subst j
  have p := r.outside _ hj
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl|rfl)|h
  · exact p.1 a
  · exact p.2 rfl
  exact p.1 (r.inside _ h).1

theorem Roles.place (r : Roles u d b Q R) (s : Roles u d b U V) (a : d ∈ u) (f : b ∉ u) :
    ∃ X Y Z, Y ∈ Finite.inside Q.length R.length U.length ∧
      Z ∈ Finite.outside Q.length R.length U.length V.length ∧ Placed X u d b Q R U V Y Z := by
  let P := front d b Q R
  let L := P ++ U ++ V
  have p := r.unique a f
  have q : ([d,b] ++ Q).Nodup := (List.nodup_append.mp p).1
  have j : paintAll L Q = sequence 2 Q.length := by
    simpa [L,P,front] using first_row [d,b] Q (R ++ U ++ V) q
  have l : paintAll L R = sequence (2+Q.length) R.length := by
    simpa only [L,P,front,List.append_assoc,List.length_append,show [d,b].length = 2 from rfl] using first_row ([d,b] ++ Q) R (U ++ V) p
  have t : paintAll L [d,b] = [1,2] := by
    simpa [L,P,front,sequence] using first_row [] [d,b] (Q ++ R ++ U ++ V)
      (by simpa using (List.nodup_append.mp q).1)
  have cp : P.length = 2+Q.length+R.length := by simp [P,front]; omega
  have z : L = P ++ U ++ V := rfl
  have y : paintAll L U ∈ Finite.inside Q.length R.length U.length := by
    rw [Finite.inside,←cp,← j]
    apply overlay_aux P U V L s.left z
    intro x h hx
    apply mem_paint
    have e := s.inside _ h
    simp only [P,front,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl|rfl)|o)|o
    · exact False.elim (e.2 rfl)
    · exact False.elim (f e.1)
    · exact o
    exact False.elim ((r.outside _ o).1 e.1)
  have w : paintAll L V ∈ Finite.outside Q.length R.length U.length V.length := by
    have b' : 2+Q.length+R.length+U.length = (P ++ U).length := by simp [cp]
    rw [Finite.outside,b',←l]
    apply overlay_aux (P ++ U) V [] L s.right (by simp [L])
    intro x h hx
    apply mem_paint
    have e := s.outside _ h
    simp only [P,front,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (((rfl|rfl)|o)|o)|o
    · exact False.elim (e.1 a)
    · exact False.elim (e.2 rfl)
    · exact False.elim (e.1 (r.inside _ o).1)
    · exact o
    exact False.elim (e.1 (s.inside _ o).1)
  have n : Named (paintChart u L) [d,b] [1,2] := t ▸ named_paint u
    (by intro i hi; simp [L,P,front]; simp at hi; grind only)
  rw [Named,List.forall₂_cons,List.forall₂_cons] at n
  refine ⟨paintChart u L,paintAll L U,paintAll L V,y,w,?_,n.1,n.2.1,?_,?_,?_,?_⟩
  · have c : ∀ i, i ∈ d :: (Q ++ U) ↔ i ∈ u ∧ i ∈ L := by
      intro i
      simp only [L,P,front,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (rfl|e|e)
        · exact ⟨a,by grind only⟩
        · exact ⟨(r.inside _ e).1,by grind only⟩
        exact ⟨(s.inside _ e).1,by grind only⟩
      rintro ⟨e,((((v|v)|v)|v)|v)|v⟩
      · exact .inl v
      · exact False.elim (f (v ▸ e))
      · exact .inr (.inl v)
      · exact False.elim ((r.outside _ v).1 e)
      · exact .inr (.inr v)
      exact False.elim ((s.outside _ v).1 e)
    have ht := says_paint c
    have d' : 2 ^ L.idxOf d = 1 := (List.cons.inj t).1
    rw [mainMask,←j,←d']
    simpa only [paintAll,List.map_cons,List.map_append] using ht
  · rw [←j]
    exact named_paint u (by intro i hi;simp [L,P,front,hi])
  · rw [←l]
    exact named_paint u (by intro i hi;simp [L,P,front,hi])
  · exact named_paint u (by intro i hi;simp [L,hi])
  exact named_paint u (by intro i hi;simp [L,hi])

end PrivateCover.Full.Finite
