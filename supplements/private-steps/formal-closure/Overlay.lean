module

public import Certificate
import all PrivateDirections

/-! All possible identifications of two lists of distinct roles, including new points. No symmetry assumption on the ambient family is required. -/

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

def sequence : ℕ → ℕ → List ℕ
  | _,0 => []
  | i,n+1 => 2^i :: sequence (i+1) n

def overlays : ℕ → List ℕ → ℕ → List (List ℕ)
  | _,_,0 => [[]]
  | i,l,n+1 =>
      (2^i :: l).flatMap fun e => (overlays (i+1) (l.erase e) n).map (fun r => e :: r)

def paintAll (L W : List α) := W.map fun a => 2 ^ L.idxOf a

theorem mem_paint (h : a ∈ W) (L : List α) : 2 ^ L.idxOf a ∈ paintAll L W :=
  List.mem_map.mpr ⟨_,h,rfl⟩

theorem first_row (P Q R : List α) (s : (P ++ Q).Nodup) :
    paintAll (P ++ Q ++ R) Q = sequence P.length Q.length := by
  induction Q generalizing P with
  | nil => rfl
  | cons a Q ih =>
    have e : a ∉ P := fun g => (List.nodup_append.mp s).2.2 a g a List.mem_cons_self rfl
    have d : (P ++ [a] ++ Q).Nodup := by simpa using s
    have j := ih (P ++ [a]) d
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
      List.length_cons,List.length_nil,zero_add] at j
    rw [paintAll,List.map_cons,List.length_cons,sequence]
    have x : (P ++ a :: Q ++ R).idxOf a = P.length := by
      simp [List.idxOf_append_of_notMem e]
    rw [x]
    simpa [paintAll] using j

theorem overlay_aux (P Q R : List α) (L : List α) (s : Q.Nodup) (x : L = P ++ Q ++ R)
    (b : ∀ a ∈ Q, a ∈ P → 2 ^ L.idxOf a ∈ Y) :
    paintAll L Q ∈ overlays P.length Y Q.length := by
  induction Q generalizing P Y with
  | nil => simp [paintAll,overlays]
  | cons a Q ih =>
    obtain ⟨aq,n⟩ := List.nodup_cons.mp s
    have h : 2 ^ L.idxOf a ∈ 2^P.length :: Y := by
      by_cases e : a ∈ P
      · exact List.mem_cons_of_mem _ (b _ List.mem_cons_self e)
      have j : L.idxOf a = P.length := by
        rw [x]
        simp [List.idxOf_append_of_notMem e]
      simp [j]
    have x' : L = (P ++ [a]) ++ Q ++ R := by simpa using x
    have g : ∀ r ∈ Q, r ∈ P ++ [a] → 2 ^ L.idxOf r ∈ Y.erase (2 ^ L.idxOf a) := by
      intro r hr ir
      have ne : r ≠ a := fun e => aq (e ▸ hr)
      have p := (List.mem_append.mp ir).resolve_right (fun k => ne (List.mem_singleton.mp k))
      have neq : 2 ^ L.idxOf r ≠ 2 ^ L.idxOf a := by
        intro j
        have m : r ∈ L := by simp [x,p]
        exact ne ((List.idxOf_inj m).mp (Nat.pow_right_injective (by decide : 2 > 1) j))
      exact (List.mem_erase_of_ne neq).mpr (b _ (List.mem_cons_of_mem _ hr) p)
    have z := ih (P ++ [a]) n x' g
    simp only [List.length_append,List.length_singleton] at z
    rw [List.length_cons,overlays]
    exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,z,rfl⟩⟩

def paintChart (u : Row α) (L : List α) : Chart α where
  core := u \ L.toFinset
  named := L.toFinset
  label := fun a => L.idxOf a
  inj := fun _ h _ _ e => (List.idxOf_inj (List.mem_toFinset.mp h)).mp e
  sep := fun _ a b => (mem_sdiff.mp b).2 a

def Named (X : Chart α) (Q : List α) (Y : List ℕ) := List.Forall₂ (Point X) Q Y

theorem named_paint (u : Row α) (h : ∀ a ∈ Q, a ∈ L) :
    Named (paintChart u L) Q (paintAll L Q) := by
  induction Q with
  | nil => exact List.Forall₂.nil
  | cons a Q ih =>
    exact List.Forall₂.cons ⟨List.mem_toFinset.mpr (h _ List.mem_cons_self),rfl⟩
      (ih fun _ g => h _ (List.mem_cons_of_mem _ g))

def mask : List ℕ → ℕ
  | [] => 0
  | i::l => i ||| mask l

theorem bits_paint (L Q : List α) :
    bits (mask (paintAll L Q)) = Q.toFinset.image (fun a => L.idxOf a) := by
  induction Q with
  | nil => simp [paintAll,mask,bits_empty]
  | cons a Q ih =>
    rw [paintAll,List.map_cons,mask,bits_or,bits_single]
    change _ ∪ bits (mask (paintAll L Q)) = _
    rw [ih]
    simp

theorem says_paint (b : ∀ a, a ∈ Q ↔ a ∈ u ∧ a ∈ L) :
    Says (paintChart u L) u (mask (paintAll L Q)) := by
  constructor
  · rw [Legal,bits_paint]
    exact image_mono (fun a => L.idxOf a)
      (show Q.toFinset ⊆ L.toFinset from fun _ x =>
        List.mem_toFinset.mpr ((b _).mp (List.mem_toFinset.mp x)).2)
  ext a
  rw [mem_val,bits_paint]
  simp only [paintChart,mem_sdiff,List.mem_toFinset,mem_image]
  constructor
  · rintro (g|⟨v,i,h,e⟩)
    · exact g.1
    have r := (b _).mp h
    exact (List.idxOf_inj r.2).mp e ▸ r.1
  intro t
  by_cases e : a ∈ L
  · exact .inr ⟨e,_,(b _).mpr ⟨t,e⟩,rfl⟩
  exact .inl ⟨t,e⟩

end PrivateCover.Full.Finite
