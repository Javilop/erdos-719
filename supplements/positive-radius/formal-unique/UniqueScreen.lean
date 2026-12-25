module

public import UniqueStates
import all PrivateDirections

/-! Reading avoidance, unique contacts and marked points from explicit local states. -/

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


def emptyState (G : Pose) (m : ℕ) := G.all fun e => !near e.1 m

def lightState (G : Pose) (m : ℕ) := G.any fun e =>
  m != e.1 && m != e.2 && G.all fun f => f == e || !near f.1 m

def shown (D : Sheet) (f : ℕ) :=
  D.modes.any fun G => G.any fun e => insideMask f e.1 || insideMask f e.2

def visible (D : Sheet) (n b : ℕ) :=
  insideMask b n && b.bitIndices.all fun i => shown D (left n (2 ^ i))

theorem from_emptyState (h : Trusted Y X D') (ok : accepted D' = true)
    (n : X.val m₁ = t ∩ X.val D'.support) (f : (D'.modes.any fun G => emptyState G m₁) = true) :
    Free Y (group X D') t := by
  obtain ⟨G,i,q⟩ := List.any_eq_true.mp f
  have p := poses h ok G i
  refine ⟨_,p.reached,?_⟩
  intro e m
  obtain ⟨j,r,rfl⟩ := mem_roster.mp m
  have z := on_slot p.support r
  exact (near_projection n z.l (h.known z.fst).1 (h.size z.fst)).mp
    (Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp q _ r))

theorem from_lightState (h : Trusted Y X D') (ok : accepted D' = true)
    (l : Legal X m₁) (n : X.val m₁ = t)
    (f : (D'.modes.any fun G => lightState G m₁) = true) : Light Y (group X D') t := by
  obtain ⟨G,i,q⟩ := List.any_eq_true.mp f
  obtain ⟨e,j,g⟩ := List.any_eq_true.mp q
  simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true'] at g
  have p := poses h ok G i
  have v := on_slot p.support j
  subst t
  refine ⟨_,p.reached,_,in_roster j,
    mt (l.inj (h.known v.fst).1).mp g.1.1,mt (l.inj (h.known v.snd).1).mp g.1.2,?_⟩
  intro a m w
  obtain ⟨d,r,rfl⟩ := mem_roster.mp m
  have z := on_slot p.support r
  exact flip (((h.known z.fst).1.avoid (h.size z.fst) _).mp
    ((g.2 d r).resolve_left (fun x => w (congrArg (readSlot X) x))))

theorem shown_face (h : Trusted Y X D') (ok : accepted D' = true)
    (w : shown D' m₁ = true) :
    ∃ s, Available Y (group X D') s ∧ ∃ p, Uses s p ∧ X.val m₁ ⊆ p := by
  obtain ⟨G,i,v⟩ := List.any_eq_true.mp w
  obtain ⟨e,j,g⟩ := List.any_eq_true.mp v
  refine ⟨_,(poses h ok G i).reached,?_⟩
  rcases Bool.or_eq_true _ _ |>.mp g with a | b
  · exact ⟨_,Uses.first (in_roster j),inside_val _ a⟩
  exact ⟨_,Uses.second (in_roster j),inside_val _ b⟩

theorem val_left (h : X.core = ∅) (m n : ℕ) : X.val (left m n) = X.val m \ X.val n := by
  ext i
  simp only [Finite.mem_val,h,notMem_empty,false_or,bits_left,mem_sdiff]
  grind only

theorem visible_marks (h : Trusted Y X D') (ok : accepted D' = true)
    (w : visible D' m₁ m₂ = true) :
    X.val m₂ ⊆ marks Y (group X D') (X.val m₁) := by
  rw [visible,Bool.and_eq_true] at w
  intro a i
  obtain ⟨b,e⟩ := (Finite.mem_val.mp i).resolve_left (by simp [h.empty])
  have g : X.label a ∈ m₂.bitIndices := List.mem_toFinset.mp e
  obtain ⟨s,r,p,q,c⟩ := shown_face h ok (List.all_eq_true.mp w.2 _ g)
  refine mem_marks.mpr ⟨inside_val _ w.1 i,s,r,p,q,Subset.trans ?_ c⟩
  rw [val_left h.empty]
  intro z l
  obtain ⟨m,n⟩ := mem_erase.mp l
  refine mem_sdiff.mpr ⟨n,fun f => ?_⟩
  obtain ⟨x,y⟩ := (Finite.mem_val.mp f).resolve_left (by simp [h.empty])
  rw [bits_single,mem_singleton] at y
  exact m (X.inj x b y)

end PrivateCover.Full.Unique
