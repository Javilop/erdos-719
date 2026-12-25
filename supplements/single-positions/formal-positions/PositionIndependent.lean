module

public import PositionSource

/-! A counting certificate for any set of pairwise incompatible pending rows. Append every untouched single and an avoiding side at every paired position. -/

@[expose] public section
noncomputable section
namespace Representatives.Positions
open Finset Representatives.Full
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}
  {mark : Row α → Row α} {m n : ℕ}

def Independent (F : Family α) (S P : Parts α) (B : Family α) :=
  (∀ t ∈ B, Pending F S P t) ∧ ∀ t ∈ B, ∀ u ∈ B, t ≠ u → ¬Compatible P t u

theorem Independent.noPair (h : Independent F S P B) (o : Product F S P)
    (m : g ∈ P) : ∃ a ∈ g.2, ∀ t ∈ B, Avoid t (side g a) := by
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp (o.pair _ m).ends
  have a : x ∈ g.2 := by rw [e];simp
  have b : y ∈ g.2 := by rw [e];simp
  by_contra ng
  push Not at ng
  obtain ⟨t,c,d⟩ := ng _ a
  obtain ⟨u,i,j⟩ := ng _ b
  have w : Touch t (side g x) := of_not_not fun z => d (not_touch.mp z)
  have v : Touch u (side g y) := of_not_not fun z => j (not_touch.mp z)
  have l : t ≠ u := by
    rintro rfl
    apply (h.1 _ c).2.2
    refine ⟨g,m,?_⟩
    intro z k
    rw [e,mem_insert,mem_singleton] at k
    rcases k with rfl | rfl
    · exact w
    exact v
  exact h.2 _ c _ i l (.inr ⟨g,m,x,a,y,b,n,w,v⟩)

theorem Independent.packing (h : Independent F S P B) (o : Product F S P) :
    ∃ C ⊆ F, Packing C ∧ #C = #B + #(S \ vertices S B) + #P := by
  have d : B ⊆ F := fun _ m => (h.1 _ m).1
  have b : Packing B := fun _ m _ l n => not_touch.mp fun q => h.2 _ m _ l n (.inl q)
  have u : ∀ i ∈ S \ vertices S B, ∀ t ∈ B, Avoid t (owner i) := by
    intro i a t m
    obtain ⟨l,r⟩ := mem_sdiff.mp a
    exact not_touch.mp fun q => r (mem_vertices.mpr ⟨t,m,mem_contacts.mpr ⟨l,q⟩⟩)
  obtain ⟨c,k,v⟩ := append_rows o.size d b owner
    (fun _ x => (o.single _ (mem_sdiff.mp x).1).present)
    (fun _ x _ y => o.ss _ (mem_sdiff.mp x).1 _ (mem_sdiff.mp y).1) u
  choose f j l using fun g : {g // g ∈ P} => h.noPair o g.property
  obtain ⟨r,s,e⟩ := append_rows (B := P.attach) o.size c k
    (fun g => side g.val (f g)) (fun g _ => (o.pair _ g.property).present _ (j g))
    (fun g _ a _ n => o.pp _ g.property _ a.property (fun q => n (Subtype.ext q)) _ (j g) _ (j a))
    (by
      intro g _ t w
      rcases mem_union.mp w with m | m
      · exact l g _ m
      obtain ⟨i,p,rfl⟩ := mem_image.mp m
      exact o.sp _ (mem_sdiff.mp p).1 _ g.property _ (j g))
  rw [card_attach,v] at e
  exact ⟨_,r,s,e⟩

theorem Independent.bound (h : Independent F S P B) (o : Product F S P)
    (n : #S + #P = packingNumber F) : #B ≤ #(vertices S B) := by
  obtain ⟨_,a,b,e⟩ := h.packing o
  have := packing_le a b
  have := card_sdiff_add_card_eq_card (vertices_sub S B)
  omega

end Representatives.Positions
