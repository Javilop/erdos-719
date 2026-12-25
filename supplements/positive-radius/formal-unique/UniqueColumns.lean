module

public import UniqueSmall
import all PrivateDirections

/-! Large B components have a common column set. All column choices at one position are present and avoid the frozen exterior. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Unique
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F M I J A B D : Finset (Row α)}
  {z t u v w p q r s x y R H : Row α}
  {a b c d e f g h i j l m n o r₁ r₂ : α}

variable [Nonempty α] {Y : Scene 4 F M}

variable {C : Row α} {k k' : Row α → α}


structure Spread (Y : Scene 4 F M) (I : Piece α) (C : Row α) : Prop where
  size : 3 ≤ #I
  count : #C = #I + 1
  mem : I ⊆ M
  family : Opt F M
  edges : CliqueB Y I
  outside : ∀ u ∈ I, ∀ b ∈ C, b ∉ Y.base u
  choices : ∀ u ∈ I, ∀ b ∈ C, Scope 4 F M I (insert b (Y.base u))

structure Assignment (I : Piece α) (C : Row α) (k : Row α → α) (b : α) : Prop where
  maps : ∀ u ∈ I, k u ∈ C
  inj : Set.InjOn k I
  member : b ∈ C
  spare : ∀ u ∈ I, k u ≠ b

theorem column_data (o : Opt F M) (s : I ⊆ M) (n : 3 ≤ #I) (e : CliqueB Y I) :
    ∃ C b, Spread Y I C ∧ Assignment I C Y.drop b ∧ ∀ u ∈ I, Y.tip u = b := by
  obtain ⟨z,m⟩ := card_pos.mp (by omega : 0 < #I)
  let b := Y.tip z
  let C := insert b (I.image Y.drop)
  have ss : ∀ u ∈ I, u ∈ singles 4 F M := fun _ h => mem_singles.mpr ⟨s h,o.sits (s h)⟩
  have t : ∀ u ∈ I, Y.tip u = b := fun u a =>
    if h : z = u then congrArg Y.tip h.symm else (e _ m _ a h).2
  have g : Set.InjOn Y.drop I := by
    intro u a v d f
    exact by_contra fun h => (e u a v d h).drops f.symm
  have l : ∀ u ∈ I, Y.drop u ≠ b := by
    intro u a
    rw [←t u a]
    have h := Y.move (ss u a)
    exact fun eq => h.fresh.2 (eq ▸ h.lost.1)
  have p : b ∉ I.image Y.drop := fun h => by
    obtain ⟨u,i,j⟩ := mem_image.mp h
    exact l u i j
  have k : #C = #I + 1 := by rw [show C = _ from rfl,card_insert_of_notMem p,card_image_of_injOn g]
  refine ⟨C,b,⟨n,k,s,o,e,?_,?_⟩,
    ⟨fun u a => mem_insert_of_mem (mem_image_of_mem _ a),g,mem_insert_self _ _,l⟩,t⟩
  · intro u i c j h
    obtain ⟨a,d⟩ := Y.base_mem.mp h
    rcases mem_insert.mp j with rfl | r
    · exact (Y.move (ss u i)).fresh.2 ((t _ i).symm ▸ a)
    obtain ⟨v,jv,rfl⟩ := mem_image.mp r
    by_cases q : u = v
    · exact d (congrArg Y.drop q.symm)
    exact (e _ i _ jv q).drop_out a
  intro u i c j
  rcases mem_insert.mp j with f | r
  · rw [f,←t u i]
    change Scope 4 F M I (insert (Y.tip u) (u.erase (Y.drop u)))
    rw [←(Y.move (ss u i)).build]
    exact private_scope (Y.good _ (ss _ i)).1 i
  obtain ⟨v,jv,rfl⟩ := mem_image.mp r
  by_cases q : u = v
  · subst v
    rw [Scene.base,insert_erase (Y.move (ss u i)).lost.1]
    exact Y.frame.in_scope (s i) i
  have ng : ¬I ⊆ {u,v} := fun a => by
    have d := card_le_card a
    rw [pair_size q] at d
    omega
  obtain ⟨w,z',hs⟩ := not_subset.mp ng
  simp only [mem_insert,mem_singleton,not_or] at hs
  have x := (double_B o (e _ i _ jv q) (e _ i _ z' (Ne.symm hs.1)) (Ne.symm hs.2)).2.1
  exact ⟨x.1,fun v' l' k' => sub_triple i jv z' (x.2 v' l' k')⟩

theorem Spread.single (g : Spread Y I C) (i : u ∈ I) : u ∈ singles 4 F M :=
  mem_singles.mpr ⟨g.mem i,g.family.sits (g.mem i)⟩

theorem Spread.four (g : Spread Y I C) (i : u ∈ I) (a : b ∈ C) :
    #(insert b (Y.base u)) = 4 := Y.frame.size _ (g.choices _ i _ a).1

theorem Spread.different (g : Spread Y I C) (i : u ∈ I) (j : v ∈ I)
    (n : u ≠ v) (a : b ∈ C) (d : c ∈ C) (f : b ≠ c) :
    Avoid 4 (insert b (Y.base u)) (insert c (Y.base v)) := by
  have e := g.edges _ i _ j n
  have l := e.1.in_base
  apply avoid_of_two (g.four i a) (mem_insert_self _ _)
    (mem_insert_of_mem l)
  · exact fun hz => (mem_insert.mp hz).elim f (g.outside _ j _ a)
  · intro h
    rcases mem_insert.mp h with p | p
    · exact g.outside _ i _ d (p ▸ l)
    exact (e.holes l).mp (Y.base_mem.mp p).1 rfl
  exact fun eq => g.outside _ i _ a (eq.symm ▸ l)

theorem Spread.shared (g : Spread Y I C) (i : u ∈ I) (j : v ∈ I) (a : b ∈ C) :
    Touch 4 (insert b (Y.base u)) (insert b (Y.base v)) := by
  by_cases q : u = v
  · rw [q]
    exact touch_self (g.four j a)
  have e := g.edges _ i _ j q
  apply touch_except (g.four i a) (Y.lost u v)
  intro x h z
  rcases mem_insert.mp h with rfl | m
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (Y.base_mem.mpr ⟨(e.holes m).mpr z,
    fun eq => e.drop_out (eq ▸ (Y.base_mem.mp m).1)⟩)

end PrivateCover.Full.Unique
