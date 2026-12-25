module

public import ApexDual

/-! Elementary pair equalities and the two-edge choice for a short path in Section 6.1. -/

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


theorem pair_ident : ({x,y} : Row α) = {z,w} ↔ (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  constructor
  · intro e
    have i : x ∈ ({z,w} : Row α) := by rw [←e];simp
    have j : y ∈ ({z,w} : Row α) := by rw [←e];simp
    have k : z ∈ ({x,y} : Row α) := by rw [e];simp
    have l : w ∈ ({x,y} : Row α) := by rw [e];simp
    simp only [mem_insert,mem_singleton] at i j k l
    grind only
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact pair_comm _ _

def fork (K : Row α) (i z : α) : Family α := {{i,z},K.erase z}

theorem Short.choose (h : Short G a b y d i) (w : α) :
    ∃ z ∈ ({a,b,d} : Row α), z ≠ w ∧ Batch G (fork {a,b,d} i z) 2 := by
  obtain ⟨ab,ay,ad,ai,by',bd,bi,yd,yi,di⟩ := h.order
  have t : ({a,b,d} : Row α).erase a = {b,d} := by simp [ab,ad]
  have u : ({a,b,d} : Row α).erase b = {a,d} := by
    ext x;simp only [mem_erase,mem_insert,mem_singleton];grind only
  have v : ({a,b,d} : Row α).erase d = {a,b} := by
    ext x;simp only [mem_erase,mem_insert,mem_singleton];grind only
  have f : Adj G b d → Batch G (fork {a,b,d} i a) 2 := by
    intro e
    unfold fork
    rw [t]
    exact Batch.two h.ak.flip e ⟨bi.symm,di.symm,ab,ad⟩
  have g : Adj G a d → Batch G (fork {a,b,d} i b) 2 := by
    intro e
    unfold fork
    rw [u]
    exact Batch.two h.bk.flip e ⟨ai.symm,di.symm,ab.symm,bd⟩
  have k : Adj G a b → Batch G (fork {a,b,d} i d) 2 := by
    intro e
    unfold fork
    rw [v]
    exact Batch.two h.jk.flip e ⟨ai.symm,bi.symm,ad.symm,bd.symm⟩
  by_cases r : a = w
  · subst w
    rcases h.left with e | ⟨e,_⟩
    · exact ⟨b,by simp,ab.symm,g e⟩
    exact ⟨d,by simp,ad.symm,k e⟩
  rcases h.right with e | ⟨e,l⟩
  · exact ⟨a,by simp,r,f e⟩
  by_cases m : b = w
  · subst w;exact ⟨d,by simp,bd.symm,k e.flip⟩
  exact ⟨b,by simp,m,g l⟩

theorem fork_avoids (m : z ∈ K) (l : y ∉ K) (d : y ≠ i) : y ∉ ground (fork K i z) := by
  have n : y ≠ z := fun e => l (e ▸ m)
  simp [fork,ground_more,ground_one,n,d,l]

theorem fork_disjoint (m : z ∈ K) (l : w ∈ K) (d : z ≠ w)
    (p : i ∉ K) (q : j ∉ K) : Disjoint (fork K i z) (fork K j w) := by
  have a : ({i,z} : Row α) ≠ {j,w} := fun e => (pair_ident.mp e).elim
    (fun s => d s.2) (fun s => p (s.1 ▸ l))
  have b : ({i,z} : Row α) ≠ K.erase w := fun e =>
    p (mem_of_mem_erase (e ▸ mem_insert_self _ _))
  have c : K.erase z ≠ ({j,w} : Row α) := fun e =>
    q (mem_of_mem_erase (e.symm ▸ mem_insert_self _ _))
  have f : K.erase z ≠ K.erase w := fun e => d ((erase_inj K m).mp e)
  apply disjoint_left.mpr
  intro t i j
  simp only [fork,mem_insert,mem_singleton] at i j
  grind only

end Representatives.Positions.Forests.ApexProof
