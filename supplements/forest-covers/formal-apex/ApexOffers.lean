module

public import ApexBasic

/-! Choices in Section 5 with one short path. Paid labels are listed separately from labels already reserved. -/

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


theorem Short.pay_mid (h : Short G a b i j k) (faj : Adj G a j) :
    Spot G b {{b,i},{a,j}} {{a,b},{b,j}} {{a,j}} {i,k} 2 3 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.bi faj ⟨ab.symm,bj,ai.symm,ij⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one aj).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.pay_last (h : Short G a b i j k) (absent : ¬Adj G a j) :
    Spot G b {{b,i},{a,k}} {{a,b},{b,j}} {{a,k}} {i,k} 2 3 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  have missing : ({a,j} : Row α) ∉ G := fun m => absent ⟨aj,m⟩
  refine ⟨Batch.two h.bi h.ak ⟨ab.symm,bk,ai.symm,ik⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one ak).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair,missing] at m ⊢
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.at_parent (h : Short G a b i j k) (fbj : Adj G b j) :
    Spot G b {{b,j},{a,i}} ∅ {{a,i}} {j,b,k} 2 4 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two fbj h.ai ⟨ab.symm,bi,aj.symm,ij.symm⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_three,?_,?_⟩
  · exact (Paid.one ai).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.free_edge (h : Short G a b i j k) :
    Spot G b {{a,i},{j,k}} {{a,b},{b,i}} {{a,i},{j,k}} {j,k} 2 4 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.ai h.jk ⟨aj,ak,ij,ik⟩,
    ?_,Nat.add_le_add card_le_two card_le_two,?_,?_⟩
  · intro t m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl | rfl
    · exact card_pair_eq_two_iff.mpr ai
    exact card_pair_eq_two_iff.mpr jk
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.paid_edge (h : Short G a b i j k) :
    Spot G b {{a,i},{j,k}} {{a,b},{b,i},{j,k}} {{a,i}} {j,k} 2 3 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.ai h.jk ⟨aj,ak,ij,ik⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one ai).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.spent_edge (h : Short G a b i j k) :
    Spot G b {{i,j},{a,k}} {{j,k}} {{i,j},{a,k}} {a,b} 2 4 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.ij h.ak ⟨ai.symm,ik,aj.symm,jk⟩,
    ?_,Nat.add_le_add card_le_two card_le_two,?_,?_⟩
  · intro t m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl | rfl
    · exact card_pair_eq_two_iff.mpr ij
    exact card_pair_eq_two_iff.mpr ak
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.no_middle (h : Short G a b i j k) (fab : Adj G a b) (absent : ¬Adj G b j) :
    Spot G b {{a,b},{i,j}} {{b,i}} {{i,j}} {a,k} 2 3 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  have missing : ({b,j} : Row α) ∉ G := fun m => absent ⟨bj,m⟩
  refine ⟨Batch.two fab h.ij ⟨ai,aj,bi,bj⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one ij).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair,missing] at m ⊢
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.at_first (h : Short G a b i j k) (fab : Adj G a b) :
    Spot G b {{a,b},{i,j}} {{j,k}} {{i,j}} {a,b} 2 3 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two fab h.ij ⟨ai,aj,bi,bj⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one ij).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.pay_end (h : Short G a b i j k) :
    Spot G b {{b,i},{a,k}} {{b,i},{b,k},{j,k}} {{a,k}} {j,a} 2 3 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.bi h.ak ⟨ab.symm,bk,ai.symm,ik⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one ak).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

end Representatives.Positions.Forests.ApexProof
