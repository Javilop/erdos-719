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

def short (D : Sheet) (G : Pose) :=
  decide (D.start.length ≤ 2) ||
    D.start.any fun e => G.any fun f => e.1 == f.1

def twoMarks (D : Sheet) (n : ℕ) :=
  decide (#(bits n) = 4) &&
    (List.range (n+1)).any fun b => decide (#(bits b) = 2) && visible D n b

theorem short_bound (h : Trusted Y X D') (ok : accepted D' = true)
    (w : short D' G = true) : #(group X D' \ rows (roster X G)) ≤ 2 := by
  have count := count_group h ok
  have f := card_sdiff_add_card_inter (group X D') (rows (roster X G))
  rcases Bool.or_eq_true _ _ |>.mp w with k | k
  · have := of_decide_eq_true k
    omega
  obtain ⟨e,j,k⟩ := List.any_eq_true.mp k
  obtain ⟨r,l,g⟩ := List.any_eq_true.mp k
  simp only [beq_iff_eq] at g
  simp only [accepted,starting,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a : readSlot X e ∈ initial Y (group X D') := by
    rw [←initial_roster h ok.1.1.1]
    exact in_roster j
  have b : (readSlot X e).1 ∈ rows (roster X G) :=
    mem_rows.mpr ⟨_,in_roster l,congrArg X.val g.symm⟩
  have l := card_pos.mpr ⟨_,mem_inter.mpr ⟨(mem_initial.mp a).1,b⟩⟩
  omega

theorem from_lightState (h : Trusted Y X D') (ok : accepted D' = true)
    (l : Legal X m₁) (n : X.val m₁ = t)
    (f : (D'.modes.any fun G => lightState G m₁ && short D' G) = true) : Light Y (group X D') t := by
  obtain ⟨G,i,q⟩ := List.any_eq_true.mp f
  rw [Bool.and_eq_true] at q
  obtain ⟨e,j,g⟩ := List.any_eq_true.mp q.1
  simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true'] at g
  have p := poses h ok G i
  have v := on_slot p.support j
  subst t
  refine ⟨_,p.reached,short_bound h ok q.2,_,in_roster j,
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

theorem from_emptyState (h : Trusted Y X D') (ok : accepted D' = true)
    (l : Legal X m₁) (n : X.val m₁ = t ∩ X.val D'.support) (size : #t = 4)
    (f : (D'.modes.any fun G => emptyState G m₁ && (short D' G || twoMarks D' m₁)) = true) :
    Free Y (group X D') t := by
  obtain ⟨G,i,q⟩ := List.any_eq_true.mp f
  rw [Bool.and_eq_true,Bool.or_eq_true] at q
  have p := poses h ok G i
  have a : ∀ e ∈ roster X G, Avoid 4 t e.1 := by
    intro e m
    obtain ⟨j,r,rfl⟩ := mem_roster.mp m
    have z := on_slot p.support r
    exact (near_projection n z.l (h.known z.fst).1 (h.size z.fst)).mp
      (Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp q.1 _ r))
  rcases q.2 with k | k
  · exact cheap_free size p.reached (short_bound h ok k) a
  rw [twoMarks,Bool.and_eq_true,decide_eq_true_eq] at k
  obtain ⟨b,_,u⟩ := List.any_eq_true.mp k.2
  rw [Bool.and_eq_true,decide_eq_true_eq] at u
  have sub : X.val m₁ ⊆ t := n ▸ inter_subset_left
  have eq := eq_of_subset_of_card_le sub (by rw [size,size_exact h.empty l,k.1])
  have g := card_le_card (visible_marks h ok u.2)
  rw [size_exact h.empty (inside_legal l ((Bool.and_eq_true _ _ |>.mp u.2).1)),eq,u.1] at g
  exact ⟨_,p.reached,p.reached.close.trans (by omega),a⟩

end PrivateCover.Full.Unique
