module

public import UniqueRoster
import all PrivateDirections

/-! Choose a maximum packing whose private rows have as many contacts as possible. Counting both orders and the diagonal keeps the comparison additive. -/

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

variable {B' : Finset (Piece α)} {s₁ s₂ s₃ : Roster α} {e₁ e₂ e₃ : Entry α}


structure Best (Y : Scene 4 F M) : Prop where
  opt : Opt F M
  score_le : ∀ s, Valid F s → #s = #M → #(M \ rows s) ≤ 6 → score s ≤ score (initial Y M)

theorem Valid.as_scene (v : Valid F s₁) (o : Opt F (rows s₁)) (Y : Scene 4 F (rows s₁)) :
    initial Y (rows s₁) = s₁ := by
  apply eq_of_subset_of_card_le
  · intro e i
    obtain ⟨j,l⟩ := mem_initial.mp i
    obtain ⟨d,a,f⟩ := mem_rows.mp j
    have q := (Y.good _ (o.singles_eq.symm ▸ mem_image_of_mem Prod.fst a)).2 _
      (v.private_row o.family.size a)
    have h : d = e := Prod.ext f (q.trans ((congrArg Y.P f).trans l.symm))
    exact h ▸ a
  rw [initial_count,v.count o.family.size]

theorem best_exists [Nonempty α] (o : Opt F M) (h₀ : Uniform F) :
    ∃ (I : Piece α) (Y : Scene 4 F I), Best Y ∧ #I = #M := by
  let choices := (F ×ˢ F).powerset.filter fun s => Valid F s ∧ #s = #M
  have inside {s : Roster α} (g : Valid F s) (h : #s = #M) : s ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,g,h⟩
    intro e i
    exact mem_product.mpr ⟨(g.good _ i).1,(g.good _ i).2.1⟩
  have h : choices.Nonempty :=
    ⟨_,inside (initial_valid o o.frame.scene (Subset.refl _)) (initial_count _ _)⟩
  obtain ⟨s,a,b⟩ := exists_max_image choices score h
  obtain ⟨v,j⟩ := (mem_filter.mp a).2
  have d := (v.count o.family.size).trans j
  have p : Opt F (rows s) := ⟨h₀.bounded _,v.sub,v.pk,fun _ e g => (o.mx _ e g).trans d.ge⟩
  exact ⟨rows s,p.frame.scene,⟨p,fun w u f _ => by rw [v.as_scene p];exact b _ (inside u (f.trans d))⟩,d⟩

theorem Opt.of_size (o : Opt F M) (x : Valid F s₁) (h : #s₁ = #M) : Maximum 4 F (rows s₁) :=
  fun _ i j => (o.mx _ i j).trans (h.ge.trans (x.count o.family.size).ge)

theorem Valid.separate (x : Valid F s₁) (e : e₁ ∈ s₁) (f : e₂ ∈ s₁)
    (m : e₁.2 = e₂.2) : e₁ = e₂ := by
  by_contra ng
  have t := (x.good _ f).2.2.2
  rw [←m] at t
  exact disjoint_tests (rev t) (x.alone _ e _ f ng)

end PrivateCover.Full.Unique
