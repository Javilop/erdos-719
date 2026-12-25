module

public import ApexDeficit

/-! Paths represented by an injective list of vertices indexed from zero. The edge count rules out extra edges. -/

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

variable {v₀ : ℕ → α} {i₀ j₀ k₀ l₀ : ℕ}

structure Line (D : Family α) (V : Row α) (n : ℕ) (v : ℕ → α) : Prop where
  size : #V = n
  count : #D + 1 = n
  on : ∀ i, i < n → v i ∈ V
  inj : ∀ i, i < n → ∀ j, j < n → v i = v j → i = j
  edge : ∀ i, i + 1 < n → ({v i,v (i+1)} : Row α) ∈ D

theorem Line.distinct (d : Line D V n v₀) (a : i₀ < n) (b : j₀ < n) (k : i₀ ≠ j₀) :
    v₀ i₀ ≠ v₀ j₀ := fun l => k (d.inj _ a _ b l)

theorem Line.points (d : Line D V n v₀) :
    (range n).image v₀ = V := by
  have f : Set.InjOn v₀ ↑(range n) :=
    fun _ i _ j => d.inj _ (mem_range.mp i) _ (mem_range.mp j)
  exact eq_of_subset_of_card_le (image_subset_iff.mpr fun _ m => d.on _ (mem_range.mp m))
    (by rw [card_image_of_injOn f,card_range,d.size])

theorem Line.edges (d : Line D V n v₀) :
    (range (n-1)).image (fun i => ({v₀ i,v₀ (i+1)} : Row α)) = D := by
  let f := fun i => ({v₀ i,v₀ (i+1)} : Row α)
  have fsub : (range (n-1)).image f ⊆ D := by
    intro _ m
    obtain ⟨i,a,rfl⟩ := mem_image.mp m
    have := mem_range.mp a
    exact d.edge i (by omega)
  have mono : ∀ i ∈ range (n-1), ∀ j ∈ range (n-1), f i = f j → j ≤ i := by
    intro i a j b e
    have := mem_range.mp a
    have := mem_range.mp b
    have l : v₀ i ∈ f j := by rw [←e];exact mem_insert_self _ _
    rcases mem_insert.mp l with h | h
    · exact (d.inj _ (by omega) _ (by omega) h).symm.le
    have p := d.inj i (by omega) (j+1) (by omega) (mem_singleton.mp h)
    omega
  have k : Set.InjOn f ↑(range (n-1)) :=
    fun i a j b e => le_antisymm (mono j b i a e.symm) (mono i a j b e)
  exact eq_of_subset_of_card_le fsub (by
    rw [card_image_of_injOn k,card_range]
    have := d.count
    omega)

theorem Line.point (d : Line D V n v₀) (a : x ∈ V) : ∃ i < n, v₀ i = x := by
  rw [←d.points] at a
  simpa only [mem_image,mem_range] using a

theorem Line.consecutive (d : Line D V n v₀) (a : t ∈ D) :
    ∃ i, i+1 < n ∧ ({v₀ i,v₀ (i+1)} : Row α) = t := by
  rw [←d.edges] at a
  obtain ⟨i,b,e⟩ := mem_image.mp a
  have := mem_range.mp b
  exact ⟨i,by omega,e⟩

theorem Line.reverse (d : Line D V n v₀) :
    Line D V n (fun i => v₀ (n-1-i)) := by
  refine ⟨d.size,d.count,fun i h => d.on _ (by omega),?_,?_⟩
  · intro i a j b e
    have := d.inj (n-1-i) (by omega) (n-1-j) (by omega) e
    omega
  intro i a
  rw [pair_comm,show n-1-i = (n-1-(i+1))+1 by omega]
  exact d.edge _ (by omega)

end Representatives.Positions.Forests.ApexProof
