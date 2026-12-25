module

public import Admission
import all PrivateDirections

/-! Induced subfamilies stated as support predicates on rows of the original family. -/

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

def Scope (k : ℕ) (F M I : Finset (Row α)) (p : Row α) :=
  p ∈ F ∧ ∀ u ∈ M, Touch k u p → u ∈ I

def Trial (k : ℕ) (F M : Finset (Row α)) (u v w : Row α) :=
  Tested k (remaining k F (M \ {u,v,w})) {u,v,w}

theorem Scope.mono (h : Scope k F M I p) (e : I ⊆ J) : Scope k F M J p :=
  ⟨h.1,fun v hv b => e (h.2 v hv b)⟩

theorem Scope.avoid (h : Scope k F M I p) (v : u ∈ M) (e : u ∉ I) : Avoid k p u :=
  flip (not_touch.mp (fun hu => e (h.2 u v hu)))

theorem scope_iff : Scope k F M I p ↔ p ∈ remaining k F (M \ I) := by
  rw [mem_remaining]
  exact ⟨fun h => ⟨h.1,fun _ e => h.avoid (mem_sdiff.mp e).1 (mem_sdiff.mp e).2⟩,
    fun h => ⟨h.1,fun u y b => by_contra fun ng =>
      disjoint_tests (rev b) (h.2 u (mem_sdiff.mpr ⟨y,ng⟩))⟩⟩

theorem private_scope (x : Private k F M u p) (a : u ∈ I) : Scope k F M I p :=
  ⟨x.1,fun _ b c => (private_owner x ⟨b,c⟩).symm ▸ a⟩

theorem Frame.in_scope (h : Frame k F M) (m : u ∈ M) (b : u ∈ I) :
    Scope k F M I u := by
  refine ⟨h.sub m,fun v hv t => ?_⟩
  by_cases e : v = u
  · exact e.symm ▸ b
  exact False.elim (disjoint_tests t (h.pk v hv u m e))

theorem Frame.trial (h : Frame k F M) (a : u ∈ M) (b : v ∈ M) (c : w ∈ M)
    (x : u ≠ v) (y : u ≠ w) (z : v ≠ w) (l : Link k F M u v)
    (m : Link k F M u w) (s : Sits k F M u ∨ Sits k F M v ∨ Sits k F M w) :
    Trial k F M u v w :=
  h.active _ a _ b _ c x y z l m s

theorem Trial.symm (h : Trial k F M u v w) : Trial k F M v u w := by
  unfold Trial at *
  rwa [insert_comm]

theorem Trial.swap (h : Trial k F M u v w) : Trial k F M u w v := by
  unfold Trial at *
  rwa [pair_comm w v]

theorem pair_pack (a : Avoid k p q) : Packing k {p,q} := by
  intro u hu v hv e
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (e rfl)
  · exact a
  · exact flip a
  · exact False.elim (e rfl)

theorem triple_pack (a : Avoid k p q) (b : Avoid k p r) (c : Avoid k q r) :
    Packing k {p,q,r} := by
  intro u hu v hv e
  rcases mem_insert.mp hu with rfl | s <;> rcases mem_insert.mp hv with rfl | t
  · exact False.elim (e rfl)
  · rcases mem_insert.mp t with rfl | t
    · exact a
    rwa [mem_singleton.mp t]
  · rcases mem_insert.mp s with rfl | s
    · exact flip a
    rw [mem_singleton.mp s]
    exact flip b
  exact pair_pack c _ s _ t e

theorem Frame.forbid (h : Frame k F M) (a : u ∈ M) (b : v ∈ M)
    (x : Scope k F M {u,v} p) (y : Scope k F M {u,v} q) (z : Scope k F M {u,v} r)
    (pq : Avoid k p q) (pr : Avoid k p r) (qr : Avoid k q r) : False := by
  have sub : ({u,v} : Finset (Row α)) ⊆ M := by
    intro j bj
    simp only [mem_insert,mem_singleton] at bj
    rcases bj with rfl | rfl <;> assumption
  have sub' : ({p,q,r} : Finset (Row α)) ⊆ remaining k F (M \ {u,v}) := by
    intro j bj
    simp only [mem_insert,mem_singleton] at bj
    rcases bj with rfl | rfl | rfl
    · exact scope_iff.mp x
    · exact scope_iff.mp y
    · exact scope_iff.mp z
  have mx := maximum_remaining h.size h.sub h.pk h.mx sub _ sub' (triple_pack pq pr qr)
  have ex := avoids_ne (h.size _ x.1) pq
  have ey := avoids_ne (h.size _ x.1) pr
  have ez := avoids_ne (h.size _ y.1) qr
  by_cases e : u = v
  · simp [ex,ey,ez,e] at mx
  simp [ex,ey,ez,e] at mx

theorem Frame.to_private (h : Frame k F M) (a : u ∈ M) (s : Scope k F M {u} p)
    (t : Touch k u p) (ne : p ≠ u) : Private k F M u p := by
  refine ⟨s.1,fun pm => disjoint_tests (rev t) (h.pk _ pm _ a ne),t,?_⟩
  exact fun _ b c => s.avoid b (fun e => c (mem_singleton.mp e))

theorem introduce (a : u ∈ I) (b : I ⊆ M)
    (x : Private k F M u p) : Private k (remaining k F (M \ I)) I u p :=
  ⟨scope_iff.mp (private_scope x a),fun t => x.2.1 (b t),x.2.2.1,
    fun _ y e => x.2.2.2 _ (b y) e⟩

end PrivateCover.Full
