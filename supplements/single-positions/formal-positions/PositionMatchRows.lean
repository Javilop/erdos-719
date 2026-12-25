module

public import PositionSlots

/-! Matching characterizes compatible assignment when skipped rows have two contacts. -/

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

variable {assign : Row α → Part α}

theorem lone_out (a : R ⊆ both F S P) (h : u ∈ lone F S P i) : u ∉ R := by
  intro l
  have b := (mem_both.mp (a l)).2
  rw [(mem_lone.mp h).2,card_singleton] at b
  omega

theorem assignment_open (a : R ⊆ both F S P) (d : Assignment F S P R assign)
    (m : Pending F S P t) (b : t ∉ R) : assign t ∈ ends F S P t := by
  refine mem_ends.mpr ⟨mem_contacts.mpr (d.owner _ m b),?_⟩
  intro u l
  obtain ⟨r,e⟩ := mem_lone.mp l
  have v := lone_out a l
  have f := mem_contacts.mpr (d.owner _ r v)
  rw [e,mem_singleton] at f
  exact d.agree _ _ m b r v f.symm

theorem enough_of_assignment (a : R ⊆ both F S P) (d : Assignment F S P R assign) :
    Enough (slots F S P) (both F S P \ R) := by
  refine enough_iff.mpr ⟨fun t => ticket F S P t (assign t),?_,?_⟩
  · intro t h u k e
    obtain ⟨m,b⟩ := mem_sdiff.mp h
    obtain ⟨l,c⟩ := mem_sdiff.mp k
    have q : assign t = assign u := congrArg Prod.fst e
    change ticket F S P t (assign t) = ticket F S P u (assign u) at e
    rw [←q] at e
    exact (ticket_only m (mem_contacts.mpr (d.owner _ (mem_both.mp m).1 b)) e).resolve_right
      (fun r => r (d.agree _ _ (mem_both.mp m).1 b (mem_both.mp l).1 c q))
  intro t h
  obtain ⟨m,b⟩ := mem_sdiff.mp h
  exact mem_image_of_mem _ (assignment_open a d (mem_both.mp m).1 b)

theorem assignment_of_enough (o : Product F S P) (s : Stable F S P)
    (p : Enough (slots F S P) (both F S P \ R)) : ∃ f, Assignment F S P R f := by
  obtain ⟨g,i,d⟩ := enough_iff.mp p
  have v : ∀ t, ∃ j, Pending F S P t → t ∉ R →
      (t ∈ both F S P ∧ g t ∈ slots F S P t ∧ j = (g t).1) ∨ t ∈ lone F S P j := by
    intro t
    by_cases h : Pending F S P t
    swap
    · exact ⟨(∅,∅),fun a => False.elim (h a)⟩
    rcases h.either o s with m | ⟨j,_,l⟩
    · exact ⟨_, fun _ a => .inl ⟨m,d t (mem_sdiff.mpr ⟨m,a⟩),rfl⟩⟩
    exact ⟨j,fun _ _ => .inr l⟩
  choose f h using v
  refine ⟨f,?_,?_⟩
  · intro t m a
    apply mem_contacts.mp
    rcases h t m a with ⟨_,b,e⟩ | b
    · exact e.symm ▸ (mem_ends.mp (mem_slots.mp b).1).1
    rw [(mem_lone.mp b).2]
    simp
  intro t u m a l b q
  rcases h t m a with ⟨c,r,e⟩ | c <;> rcases h u l b with ⟨k,w,j⟩ | k
  · by_contra ng
    obtain ⟨z,x⟩ := mem_slots.mp r
    obtain ⟨y,v⟩ := mem_slots.mp w
    have eq : (g t).1 = (g u).1 := e.symm.trans (q.trans j)
    have h' := i (mem_sdiff.mpr ⟨c,a⟩) (mem_sdiff.mpr ⟨k,b⟩)
      (x.trans ((same_ticket o c k (mem_ends.mp z).1 (eq.symm ▸ (mem_ends.mp y).1) ng).trans
      ((congrArg (ticket F S P u) eq).trans v.symm)))
    rw [h'] at ng
    exact ng (.inl (by rw [Touch,inter_self,o.size _ l.1];decide))
  · rw [←q,e] at k
    exact (mem_ends.mp (mem_slots.mp r).1).2 u k
  · rw [q,j] at c
    exact ((mem_ends.mp (mem_slots.mp w).1).2 t c).symm
  rw [q] at c
  exact lone_compatible o s c k

theorem assignment_match (o : Product F S P) (s : Stable F S P)
    (a : R ⊆ both F S P) :
    (∃ f, Assignment F S P R f) ↔ Enough (slots F S P) (both F S P \ R) :=
  ⟨fun ⟨_,d⟩ => enough_of_assignment a d,assignment_of_enough o s⟩

end Representatives.Positions
