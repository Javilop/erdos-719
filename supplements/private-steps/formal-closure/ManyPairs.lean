module

public import TwoPairs
public import WidePayment
import all PrivateDirections

/-! Use a directed triangle and send every other pair to its first vertex. At most two holes per forbidden pair must be avoided. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g i j l m n : α}

variable [Nonempty α]

variable {Y : Scene k F M}

variable {P C : Row α → Row α}

omit [Nonempty α] in
theorem no_reciprocal {β : Type*} [DecidableEq β] {V : Finset β} (h : 3 ≤ #V) :
    ∃ f : β → β, ∀ i, f i ∈ V ∧ f i ≠ i ∧ f (f i) ≠ i := by
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq h
  obtain ⟨i,j,l,ij,il,jl,rfl⟩ := card_eq_three.mp c
  have hi : i ∈ V := sub (by simp)
  have hj : j ∈ V := sub (by simp)
  have hl : l ∈ V := sub (by simp)
  refine ⟨fun x => if x = i then j else if x = j then l else i,fun x => ?_⟩
  by_cases a : x = i
  · simp [a,ij.symm,il.symm,hj]
  by_cases b : x = j
  · simp [b,ij.symm,jl.symm,il.symm,hl,ij]
  simp [a,b,hi,Ne.symm a,Ne.symm b]

theorem Duo.direct (ord : Finset (Row α) → Duo Y t P) (d : Wide Y t P)
    (s : 3 ≤ #(edges Y t P)) (x : I ∈ edges Y t P) (y : J ∈ edges Y t P) (n : J ≠ I) :
    ∃ R : Raid Y t P, R.aux.pair = ord I ∧
      ∀ K ∈ edges Y t P, K ≠ I → R.aux.dir ∈ (ord K).holes → J = K := by
  let V := ((edges Y t P).erase I).erase J
  have v : #V + 2 = #(edges Y t P) := by
    have r := card_erase_add_one x
    have a := card_erase_add_one (mem_erase.mpr ⟨n,y⟩)
    unfold V
    omega
  have b := unionBound V (fun K => (ord K).holes) 2 (fun _ _ => (ord _).hole_size.le)
  have f := (ord I).open_count d (by omega)
  have p : ¬ (ord I).free ⊆ V.biUnion (fun K => (ord K).holes) :=
    fun m => (by have a := card_le_card m;omega)
  obtain ⟨i,hi,ng⟩ := not_subset.mp p
  obtain ⟨G,o,r,e⟩ := (ord I).select hi
  obtain ⟨R,g⟩ := G.free_raid e
  refine ⟨_,g ▸ o,fun K h l a => ?_⟩
  rw [g,r] at a
  by_contra m
  exact ng (mem_biUnion.mpr ⟨K,mem_erase.mpr ⟨Ne.symm m,mem_erase.mpr ⟨l,h⟩⟩,a⟩)

theorem Pending.not_many (g : Pending Y t P) (d : Wide Y t P)
    (s : 3 ≤ #(edges Y t P)) : False := by
  obtain ⟨u,v,c⟩ := g.exists
  let first : Duo Y t P := ⟨u,v,g,c⟩
  have order (I) : ∃ E : Duo Y t P, I ∈ edges Y t P → E.edge = I := by
    by_cases h : I ∈ edges Y t P
    · obtain ⟨E,a⟩ := mem_edges.mp h
      exact ⟨E,fun _ => a⟩
    exact ⟨first,fun i => False.elim (h i)⟩
  choose ord ho using order
  obtain ⟨f,l⟩ := no_reciprocal s
  have sel {I} (i : I ∈ edges Y t P) := Duo.direct ord d s i (l I).1 (l I).2.1
  obtain ⟨dummy,_⟩ := sel first.member
  have pick (I) : ∃ R : Raid Y t P, I ∈ edges Y t P → R.aux.pair = ord I ∧
      ∀ K ∈ edges Y t P, K ≠ I → R.aux.dir ∈ (ord K).holes → f I = K := by
    by_cases h : I ∈ edges Y t P
    · obtain ⟨R,a⟩ := sel h
      exact ⟨R,fun _ => a⟩
    exact ⟨dummy,fun i => False.elim (h i)⟩
  choose R e using pick
  have edge (I) (i : I ∈ edges Y t P) : (R I).edge = I := by
    rw [Raid.edge,(e I i).1,ho I i]
  apply Raid.impossible g R edge
  intro I i J j n
  have m : (R I).edge ≠ (R J).edge := by rwa [edge I i,edge J j]
  by_cases a : (R I).aux.dir ∈ (R J).aux.pair.holes
  swap
  · exact Raid.away m a
  apply Apart.flip
  apply Raid.away m.symm
  intro b
  rw [(e J j).1] at a
  rw [(e I i).1] at b
  have z := (e I i).2 J j n.symm a
  have w := (e J j).2 I i n b
  exact (l I).2.2 (by rw [z,w])

theorem Scene.width (Y : Scene k F M) (b : 5 ≤ k) : Width Y := by
  intro t P g d
  have n := g.count
  by_cases e : #(edges Y t P) = 1
  · obtain ⟨u,v,c⟩ := g.exists
    let x : Duo Y t P := ⟨u,v,g,c⟩
    exact x.no_sole d b (g.singleton e x)
  by_cases h : #(edges Y t P) = 2
  · exact g.not_two d b h
  exact g.not_many d (by omega)

theorem Frame.high_cover (h : Frame k F M) (b : 5 ≤ k) : Covered k F M :=
  h.scene.wide_cover b (h.scene.width b)

end PrivateCover.Full
