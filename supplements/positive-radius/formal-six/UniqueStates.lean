module

public import UniqueSlotScore
import all PrivateDirections

/-! A verified sequence of transitions from the original roster supplies all the test states used at a small component. -/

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

open _root_.PrivateCover.Full.Finite

variable {X : Chart α} {T : Board} {L W V : List ℕ} {a₁ a₂ m₁ m₂ b₁ j₁ j₂ : ℕ}

variable {Y : Scene 4 F M} {D' : Sheet} {G H' : Pose} {j' : Slot} {i' : Entry α}


def supportedBy (G H : Pose) := H.all fun e => G.any fun f => e.1 == f.1 || e.1 == f.2

def correctPose (D : Sheet) (G : Pose) :=
  onSheet D G && ordered G && G.length == D.start.length && decide (total D.start ≤ total G)

def walks (D : Sheet) : List Pose → List Pose → Bool
  | _, [] => true
  | L, G :: R => correctPose D G && (L.any fun H => supportedBy H G) && walks D (G :: L) R

def Sheet.modes (D : Sheet) := D.start :: D.states

def starting (D : Sheet) := singleCards D && onSheet D D.start && ordered D.start
def accepted (D : Sheet) := starting D && (decide (D.start.length ≤ 3) && walks D [D.start] D.states)

theorem support_move (g : supportedBy G H' = true) (X : Chart α) :
    Next (roster X G) (roster X H') := by
  intro i e
  obtain ⟨j,f,rfl⟩ := mem_roster.mp e
  obtain ⟨a,m,x⟩ := List.any_eq_true.mp (List.all_eq_true.mp g _ f)
  refine ⟨_,in_roster m,?_⟩
  simp only [Bool.or_eq_true,beq_iff_eq] at x
  exact x.imp (congrArg X.val) (congrArg X.val)

theorem correct_state (t : Trusted Y X D') (h : starting D' = true)
    (e : correctPose D' G = true) : LocalState Y (group X D') (roster X G) := by
  simp only [starting,Bool.and_eq_true] at h
  simp only [correctPose,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨a,b⟩,c⟩ := h
  obtain ⟨⟨⟨f,g⟩,l⟩,i⟩ := e
  refine ⟨(slots_valid t f g).1,?_,scope_slot t f,?_⟩
  · rw [roster_count t f g,l,←roster_count t b c,initial_roster t a,initial_count]
  rw [←initial_roster t a,roster_score t b c,roster_score t f g]
  exact i

structure ReadyPose (Y : Scene 4 F M) (X : Chart α) (D : Sheet) (G : Pose) : Prop where
  reached : Available Y (group X D) (roster X G)
  support : onSheet D G = true

theorem walk_cases (t : Trusted Y X D') (a : starting D' = true) {L S : List Pose}
    (size : #(group X D') ≤ 3) (h : ∀ G ∈ L, ReadyPose Y X D' G) (w : walks D' L S = true) :
    ∀ G ∈ S, ReadyPose Y X D' G := by
  induction S generalizing L with
  | nil => simp
  | cons G S ih =>
    rw [walks,Bool.and_eq_true,Bool.and_eq_true] at w
    obtain ⟨H,m,b⟩ := List.any_eq_true.mp w.1.2
    have g : ReadyPose Y X D' G := by
      refine ⟨(h H m).reached.extend (support_move b X) (correct_state t a w.1.1)
        ((card_le_card sdiff_subset).trans size),?_⟩
      simp only [correctPose,Bool.and_eq_true] at w
      exact w.1.1.1.1.1
    have r : ∀ q ∈ G :: L, ReadyPose Y X D' q := by
      rw [List.forall_mem_cons]
      exact ⟨g,h⟩
    rw [List.forall_mem_cons]
    exact ⟨g,ih r w.2⟩

theorem poses (t : Trusted Y X D') (a : accepted D' = true) :
    ∀ G ∈ D'.modes, ReadyPose Y X D' G := by
  rw [accepted,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
  have h := a.1
  simp only [starting,Bool.and_eq_true] at h
  have r : ReadyPose Y X D' D'.start := by
    refine ⟨?_,h.1.2⟩
    rw [initial_roster t h.1.1]
    exact walk_init _ _
  rw [Sheet.modes,List.forall_mem_cons]
  have e : #(group X D') = D'.start.length := by
    rw [←roster_count t h.1.2 h.2,initial_roster t h.1.1,initial_count]
  exact ⟨r,walk_cases t a.1 (e.le.trans a.2.1) (by simpa using r) a.2.2⟩

theorem count_group (t : Trusted Y X D') (a : accepted D' = true) :
    #(group X D') = D'.start.length := by
  simp only [accepted,starting,Bool.and_eq_true] at a
  rw [←roster_count t a.1.1.2 a.1.2,initial_roster t a.1.1.1,initial_count]

end PrivateCover.Full.Unique
