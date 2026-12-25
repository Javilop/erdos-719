module

public import BoardChecks
import all PrivateDirections

/-! Completeness of the local pool. Additional members of a restricted family must be common neighbours. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Finite
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g : α} {i j l m n o : ℕ}

variable {X : Chart α}

variable {T : Board} {C E G : Card} {L W V : List ℕ}

def Card.start (c : Card) := c.id :: c.priv

def neighbours (m n : ℕ) :=
  if tail (tail (left m n)) == 0 then around m n else []

theorem neighbours_eq (s : #(bits (left m n)) = 2) : neighbours m n = around m n := by
  let d := left m n
  have proper : tail d < d := by
    have g : d ≠ 0 := by intro e;change #(bits d) = 2 at s;rw [e,bits_empty,card_empty] at s;omega
    exact lt_of_le_of_lt Nat.and_le_right (by omega : d - 1 < d)
  have st : #(bits (tail d)) < #(bits d) :=
    card_lt_card ⟨tail_sub _,fun l => proper.ne (bits_inj (Subset.antisymm (tail_sub _) l))⟩
  change #(bits d) = 2 at s
  have l := small.mpr (by omega : #(bits (tail d)) ≤ 1)
  exact ite_eq_left (beq_iff_eq.mpr l)

def candidates (x y z : Card) :=
  x.start ++ y.start ++ z.start ++
    neighbours x.id y.id ++ neighbours x.id z.id ++ neighbours y.id z.id

theorem any_owner (h : Frame k F M) (g : t ∈ F) : ∃ u, Own k M t u := by
  by_cases b : t ∈ M
  · exact ⟨_,b,touch_self (h.size _ g)⟩
  by_contra ng
  obtain ⟨u,_,e,_⟩ := h.conflict (t := t) ⟨g,b⟩ (P := id)
    (fun u e => False.elim (ng ⟨u,e⟩))
  exact ng ⟨u,e⟩

theorem one_seen (h : Frame k F M) (y : u ∈ M) (ht : t ∈ F)
    (b : Touch k u t) (f : ∀ x ∈ M, Touch k x t → x = u) :
    t = u ∨ Private k F M u t := by
  by_cases e : t = u
  · exact .inl e
  exact .inr (h.to_private y ⟨ht,fun _ x l => mem_singleton.mpr (f _ x l)⟩ b e)

theorem Correct.one (a : Correct k F M X C) (h : Frame k F M) (ht : t ∈ F)
    (b : Touch k (X.val C.id) t) (f : ∀ x ∈ M, Touch k x t → x = X.val C.id) :
    ∃ i ∈ C.start, Says X t i := by
  rcases one_seen h a.mem ht b f with rfl | l
  · exact ⟨C.id,List.mem_cons_self, a.legal,rfl⟩
  obtain ⟨i,e,j⟩ := a.full _ l
  exact ⟨i,List.mem_cons_of_mem _ e,(a.options i e).1,j⟩

theorem Correct.both (a : Correct k F M X C) (b : Correct k F M X E) (h : Frame k F M)
    (e : C.id ≠ E.id) (ht : t ∈ F) (x : Touch k (X.val C.id) t)
    (y : Touch k (X.val E.id) t) :
    ∃ i ∈ neighbours C.id E.id, Says X t i := by
  have p := h.pk _ a.mem _ b.mem (mt (a.legal.inj b.legal).mp e)
  have t' := (common (h.size _ ht) x y p).1
  have r := card_sdiff_add_card_inter (X.val C.id) (X.val E.id)
  have s := a.size h
  have d : #(bits (left C.id E.id)) = 2 := by rw [a.legal.size]; omega
  rw [neighbours_eq d]
  exact Says.around ⟨a.legal,rfl⟩ ⟨b.legal,rfl⟩ (a.size h) (b.size h) (h.size _ ht)
    (h.pk _ a.mem _ b.mem (mt (a.legal.inj b.legal).mp e)) x y

theorem Correct.all_rows (a : Correct k F M X C) (b : Correct k F M X E)
    (c : Correct k F M X G) (h : Frame k F M)
    (uv : C.id ≠ E.id) (uw : C.id ≠ G.id) (vw : E.id ≠ G.id)
    (ht : Scope k F M {X.val C.id, X.val E.id, X.val G.id} t) :
    ∃ i ∈ candidates C E G, Says X t i := by
  have every (u) (y : u ∈ M) (r : Touch k u t) :
      u = X.val C.id ∨ u = X.val E.id ∨ u = X.val G.id := by
    simpa only [mem_insert,mem_singleton] using ht.2 u y r
  by_cases x : Touch k (X.val C.id) t
  · by_cases y : Touch k (X.val E.id) t
    · obtain ⟨i,l,j⟩ := a.both b h uv ht.1 x y
      exact ⟨i,by simp [candidates,l],j⟩
    by_cases z : Touch k (X.val G.id) t
    · obtain ⟨i,l,j⟩ := a.both c h uw ht.1 x z
      exact ⟨i,by simp [candidates,l],j⟩
    obtain ⟨i,l,j⟩ := a.one h ht.1 x fun u m s => by
      have := every u m s
      grind only
    exact ⟨i,by simp [candidates,l],j⟩
  by_cases y : Touch k (X.val E.id) t
  · by_cases z : Touch k (X.val G.id) t
    · obtain ⟨i,l,j⟩ := b.both c h vw ht.1 y z
      exact ⟨i,by simp [candidates,l],j⟩
    obtain ⟨i,l,j⟩ := b.one h ht.1 y fun u m s => by
      have := every u m s
      grind only
    exact ⟨i,by simp [candidates,l],j⟩
  have z : Touch k (X.val G.id) t := by
    obtain ⟨u,m,s⟩ := any_owner h ht.1
    have := every u m s
    grind only
  obtain ⟨i,l,j⟩ := c.one h ht.1 z fun u m s => by
    have := every u m s
    grind only
  exact ⟨i,by simp [candidates,l],j⟩

end PrivateCover.Full.Finite
