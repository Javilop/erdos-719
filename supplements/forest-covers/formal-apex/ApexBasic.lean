module

public import ApexLocal

/-! Basic, matched and improved choices in Sections 3 and 4. Every link edge is covered. -/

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


theorem Short.basic (h : Short G a b i j k) :
    Spot G b {{i,j},{a,k}} {{i,j},{j,k}} {{a,k}} {a,b} 2 3 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.ij h.ak ⟨ai.symm,ik,aj.symm,jk⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one ak).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Long.basic (h : Long G a b i j k l w) :
    Spot G b {{i,j},{l,w}} {{i,j},{j,k},{k,l},{l,w}} ∅ {a,b} 2 2 := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  refine ⟨Batch.two h.ij h.lw ⟨il,iw,jl,jw⟩,
    ?_,Nat.add_le_add (le_of_eq card_empty) card_le_two,?_,?_⟩
  · exact Paid.empty.pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Long.bonus (h : Long G a b i j k l w) :
    Spot G b {{i,j},{k,l},{a,w}} {{i,j},{j,k},{k,l},{l,w}} {{a,w}} {a,b} 3 3 := by
  obtain ⟨ab,ai,aj,ak,al,aw,bi,bj,bk,bl,bw,ij,ik,il,iw,jk,jl,jw,kl,kw,lw⟩ := h.order
  refine ⟨Batch.three h.ij h.kl h.aw ⟨ik,il,jk,jl⟩ ⟨ai.symm,iw,aj.symm,jw⟩ ⟨ak.symm,kw,al.symm,lw⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one aw).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl | rfl <;> simp at v ⊢

theorem Short.hidden (h : Short G a b i j k) (faj : Adj G a j) (absent : ¬Adj G b j) :
    Spot G b {{b,i},{a,j}} {{a,b}} {{a,j}} {i,k} 2 3 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  have missing : ({b,j} : Row α) ∉ G := fun m => absent ⟨bj,m⟩
  refine ⟨Batch.two h.bi faj ⟨ab.symm,bj,ai.symm,ij⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one aj).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair,missing] at m ⊢
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.at_apex (h : Short G a b i j k) (fab : Adj G a b) :
    Spot G b {{a,b},{i,j}} ∅ {{i,j}} {a,b,k} 2 4 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two fab h.ij ⟨ai,aj,bi,bj⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_three,?_,?_⟩
  · exact (Paid.one ij).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.at_end (h : Short G a b i j k) :
    Spot G b {{b,i},{j,k}} {{i,j},{j,k}} ∅ {a,b} 2 2 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two h.bi h.jk ⟨bj,bk,ij,ik⟩,
    ?_,Nat.add_le_add (le_of_eq card_empty) card_le_two,?_,?_⟩
  · exact Paid.empty.pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

theorem Short.at_middle (h : Short G a b i j k) (fbj : Adj G b j) :
    Spot G b {{b,j},{a,i}} {{a,b},{b,i},{j,k}} {{a,i}} {j,k} 2 3 := by
  obtain ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩ := h.order
  refine ⟨Batch.two fbj h.ai ⟨ab.symm,bi,aj.symm,ij.symm⟩,
    ?_,Nat.add_le_add (card_singleton _).le card_le_two,?_,?_⟩
  · exact (Paid.one ai).pairs
  · intro t m
    rcases h.edges _ m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [meet_pair]
  intro t m v
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl | rfl <;> simp at v ⊢

end Representatives.Positions.Forests.ApexProof
