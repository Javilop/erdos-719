module

public import UniqueConclusion
import all PrivateDirections

/-! A local test for the sharp bound. With a maximum packing fixed, only equally large packings moving at most six representatives enter either comparison. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Submission
open Finset Full Full.Unique
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M N A B C H : Finset (Finset α)} {s t u v w p q V : Finset α}


/-- Number of ordered pairs of positions whose private lists have a contact.
Under uniqueness this is the number of positions plus twice the edge count. -/
def privateContacts (F M : Finset (Finset α)) :=
  #((M ×ˢ M).filter fun z => adjacent 4 F M z.1 z.2)

theorem privateContacts_def (F M : Finset (Finset α)) :
    privateContacts F M = #((M ×ˢ M).filter fun z =>
      ∃ p q, replacement 4 F M z.1 p ∧ replacement 4 F M z.2 q ∧ 4 ≤ #(p ∩ q) + 1) := rfl

/-- The local part of the hypothesis. The central packing and maximum
cardinality are verified separately. -/
def radiusSix (F M : Finset (Finset α)) : Prop :=
  ∀ N ⊆ F, packing 4 N → #N = #M → #(M \ N) ≤ 6 →
    (∀ u ∈ N, ∃! p, replacement 4 F N u p) ∧ privateContacts F N ≤ privateContacts F M

def localFamily (F : Finset (Finset α)) : Prop :=
  (∀ t ∈ F, #t = 4) ∧ ∃ M ⊆ F, packing 4 M ∧ (∀ R ⊆ F, packing 4 R → #R ≤ #M) ∧
    radiusSix F M

theorem privateContacts_eq {r : Roster α} (size : ∀ t ∈ F, #t = 4)
    (v : Valid F r) (test : ∀ u ∈ rows r, ∃! p, replacement 4 F (rows r) u p) :
    score r = privateContacts F (rows r) := by
  apply card_bij (fun z _ => (z.1.1,z.2.1))
  · rintro ⟨e,f⟩ h
    obtain ⟨i,j,n⟩ := mem_meet.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_rows.mpr ⟨e,i,rfl⟩,mem_rows.mpr ⟨f,j,rfl⟩⟩,
      e.2,f.2,v.private_row size i,v.private_row size j,n⟩
  · rintro ⟨e,f⟩ h ⟨e',f'⟩ h' q
    obtain ⟨i,j,_⟩ := mem_meet.mp h
    obtain ⟨i',j',_⟩ := mem_meet.mp h'
    exact Prod.ext (v.injective size i i' (Prod.mk.inj q).1) (v.injective size j j' (Prod.mk.inj q).2)
  rintro ⟨u,w⟩ h
  change (u,w) ∈ (rows r ×ˢ rows r).filter (fun z => adjacent 4 F (rows r) z.1 z.2) at h
  obtain ⟨l,p,q,a,b,x⟩ := mem_filter.mp h
  obtain ⟨i,j⟩ : u ∈ rows r ∧ w ∈ rows r := mem_product.mp l
  obtain ⟨e,m,rfl⟩ := mem_rows.mp i
  obtain ⟨f,n,rfl⟩ := mem_rows.mp j
  have p' := (test _ i).unique (v.private_row size m) a
  have q' := (test _ j).unique (v.private_row size n) b
  refine ⟨(e,f),mem_meet.mpr ⟨m,n,?_⟩,rfl⟩
  rw [p',q']
  exact x

theorem radiusSix.opt (test : radiusSix F M) (size : ∀ t ∈ F, #t = 4)
    (sub : M ⊆ F) (pk : packing 4 M) (maximum : ∀ R ⊆ F, packing 4 R → #R ≤ #M) :
    Opt F M := by
  refine ⟨⟨size,?_⟩,sub,pk,maximum⟩
  intro N a b c d
  exact (test N a b (Nat.le_antisymm (maximum N a b) (c _ sub pk)) d).1

theorem radiusSix.best (test : radiusSix F M) (o : Opt F M) (Y : Scene 4 F M) :
    Best Y := by
  have e : score (initial Y M) = privateContacts F M := by
    have h : ∀ u ∈ rows (initial Y M), ∃! p, replacement 4 F (rows (initial Y M)) u p := by
      rw [initial_rows]
      exact (test _ o.sub o.pk rfl (by simp)).1
    rw [privateContacts_eq o.family.size (initial_valid o Y (Subset.refl _)) h,initial_rows]
  refine ⟨o,?_⟩
  intro r v k d
  have g := test _ v.sub v.pk ((v.count o.family.size).trans k) d
  rw [e,privateContacts_eq o.family.size v g.1]
  exact g.2

/-- Sharp bound with a single local condition of radius six. -/
theorem four_unique_local (size : ∀ u ∈ F, #u = 4) (sub : M ⊆ F) (pk : packing 4 M)
    (maximum : ∀ R ⊆ F, packing 4 R → #R ≤ #M) (test : radiusSix F M) :
    ∃ C : Finset (Finset α), (∀ a ∈ C, #a = 3) ∧ 3 * #C ≤ 5 * #M ∧
      ∀ t ∈ F, ∃ a ∈ C, a ⊆ t := by
  by_cases n : F.Nonempty
  swap
  · exact ⟨∅,by simp,by simp,fun _ e => False.elim (n ⟨_,e⟩)⟩
  obtain ⟨u,i⟩ := n
  obtain ⟨a,_⟩ := card_pos.mp (by rw [size _ i]; decide : 0 < #u)
  let : Nonempty α := ⟨a⟩
  have o := test.opt size sub pk maximum
  obtain ⟨Z⟩ := market_exists (test.best o o.frame.scene)
  obtain ⟨C,h,b,g⟩ := Z.cover
  exact ⟨C,fun x j => by have := h x j;omega,b,g⟩

end PrivateCover.Submission
