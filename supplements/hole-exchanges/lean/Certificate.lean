import Std

/-!
Projected conditions for restoring missing faces.
Javi Lopez, with OpenAI Codex. MIT licence.

B is symmetric adjacency on positions, C the present set, Y the deletion
set, W the inserted set, J the lifted matching. The hypotheses on J
encode its support, symmetry and uniqueness of partners. We use
predicates on an arbitrary type, with no finiteness assumption.
-/

namespace HoleExchanges

section Projection

variable {V : Type} (B J : V → V → Prop) (C Y W : V → Prop)

def Kept (x : V) : Prop := C x ∧ ¬ Y x
def Now (x : V) : Prop := Kept C Y x ∨ W x
def Used (x : V) : Prop := ∃ y, J x y
def GoodAdditions : Prop :=
  ∀ x y, W x → (W y ∨ Kept C Y y) → ¬ B x y
def Vacant (x : V) : Prop :=
  Kept C Y x ∧ ∀ z, Kept C Y z → ¬ B x z
def Ordinary (x : V) : Prop := Y x ∨ Vacant B C Y x
def Component (x y : V) : Prop :=
  Kept C Y x ∧ Kept C Y y ∧
  (∀ z, Kept C Y z → B x z → z = y) ∧
  (∀ z, Kept C Y z → B y z → z = x)
def PartnerRule : Prop :=
  ∀ x y, J x y →
    (Ordinary B C Y x ∧ Ordinary B C Y y) ∨ Component B C Y x y

/-- After a move the only edges allowed use two old positions. -/
def NoNew : Prop :=
  ∀ x y, Now C Y W x → Now C Y W y → B x y → ¬ J x y → C x ∧ C y

/-- No surviving edge can meet either endpoint of the lifted matching. -/
def Avoid : Prop :=
  ∀ x y, Now C Y W x → Now C Y W y → B x y → ¬ J x y → ¬ Used J x

theorem additions_iff
    (sym : ∀ x y, B x y → B y x)
    (old : ∀ x y, J x y → C x)
    (absent : ∀ x, W x → ¬ C x) :
    NoNew B J C Y W ↔ GoodAdditions B C Y W := by
  constructor
  · intro h x y wx hy b
    have ny : Now C Y W y := Or.symm hy
    have no : ¬ J x y := fun j => absent x wx (old x y j)
    exact absent x wx (h x y (.inr wx) ny b no).1
  · intro h x y nx ny b _
    constructor
    · rcases nx with k | w
      · exact k.1
      · exact False.elim (h x y w (Or.symm ny) b)
    · rcases ny with k | w
      · exact k.1
      · exact False.elim (h y x w (Or.symm nx) (sym x y b))

theorem classify [DecidablePred Y] [∀ x y, Decidable (J x y)]
    (avoid : Avoid B J C Y W)
    (old : ∀ x y, J x y → C x)
    (flip : ∀ x y, J x y → J y x)
    (unique : ∀ x y z, J x y → J x z → y = z) :
    PartnerRule B J C Y := by
  have only : ∀ x y, J x y → Kept C Y x →
      ∀ z, Kept C Y z → B x z → z = y := by
    intro x y j hx z hz edge
    by_cases h : J x z
    · exact unique x z y h j
    · exact False.elim (avoid x z (.inl hx) (.inl hz) edge h ⟨y,j⟩)
  have pay : ∀ x y, J x y → Y y → Ordinary B C Y x := by
    intro x y j hy
    by_cases hx : Y x
    · exact .inl hx
    · have kept : Kept C Y x := ⟨old x y j, hx⟩
      refine .inr ⟨kept, ?_⟩
      intro z hz edge
      exact hz.2 ((only x y j kept z hz edge).symm ▸ hy)
  intro x y j
  have j' := flip x y j
  by_cases hx : Y x
  · exact .inl ⟨.inl hx, pay y x j' hx⟩
  by_cases hy : Y y
  · exact .inl ⟨pay x y j hy, .inl hy⟩
  have kx : Kept C Y x := ⟨old x y j, hx⟩
  have ky : Kept C Y y := ⟨old y x j', hy⟩
  exact .inr ⟨kx, ky, only x y j kx, only y x j' ky⟩

theorem sufficient
    (absent : ∀ x, W x → ¬ C x)
    (add : NoNew B J C Y W)
    (rule : PartnerRule B J C Y) :
    Avoid B J C Y W := by
  intro x y nx ny b no used
  have old := add x y nx ny b no
  have kx : Kept C Y x := nx.resolve_right fun w => absent x w old.1
  have ky : Kept C Y y := ny.resolve_right fun w => absent y w old.2
  obtain ⟨z,j⟩ := used
  rcases rule x z j with ordinary | component
  · rcases ordinary.1 with hx | vacant
    · exact kx.2 hx
    · exact vacant.2 y ky b
  · exact no ((component.2.2.1 y ky b).symm ▸ j)

theorem projection_iff [DecidablePred Y] [∀ x y, Decidable (J x y)]
    (sym : ∀ x y, B x y → B y x)
    (old : ∀ x y, J x y → C x)
    (flip : ∀ x y, J x y → J y x)
    (unique : ∀ x y z, J x y → J x z → y = z)
    (absent : ∀ x, W x → ¬ C x) :
    (NoNew B J C Y W ∧ Avoid B J C Y W) ↔
      (GoodAdditions B C Y W ∧ PartnerRule B J C Y) := by
  have add := additions_iff B J C Y W sym old absent
  constructor
  · intro h
    exact ⟨add.mp h.1, classify B J C Y W h.2 old flip unique⟩
  · intro h
    have no := add.mpr h.1
    exact ⟨no, sufficient B J C Y W absent no h.2⟩

#print axioms additions_iff
#print axioms classify
#print axioms sufficient
#print axioms projection_iff

end Projection

section Incidence


/-!
Incidence transfer. V is the position type, I indexes the points of the
nonempty core, F is the face type and R is the row type. An incident
face of a lifted edge is a star face or one of its opposite faces.
-/
variable {V I F R : Type} (star : V → F) (opp : V → V → I → F)
    (H : F → Prop) (J : V → V → Prop) (Y W : V → Prop)

def C (x : V) : Prop := H (star x)
def Graph (x y : V) : Prop := x ≠ y ∧ ∀ i, H (opp x y i)

def InLift (x y : V) (f : F) : Prop :=
  f = star x ∨ f = star y ∨ ∃ i, f = opp x y i

def InOpp (f : F) : Prop :=
  ∃ x y i, J x y ∧ f = opp x y i

def Deleted (f : F) : Prop :=
  (∃ x, Y x ∧ f = star x) ∨ InOpp opp J f

def Updated (f : F) : Prop :=
  (H f ∧ ¬ Deleted star opp J Y f) ∨ (∃ x, W x ∧ f = star x)

theorem lift_present
    (old : ∀ x y, J x y → C star H x)
    (flip : ∀ x y, J x y → J y x)
    (edge : ∀ x y, J x y → Graph opp H x y)
    (x y : V) (xy : J x y) (f : F) (mem : InLift star opp x y f) : H f := by
  rcases mem with hx | hy | ⟨i,hi⟩
  · rw [hx]
    exact old x y xy
  · rw [hy]
    exact old y x (flip x y xy)
  · rw [hi]
    exact (edge x y xy).2 i

theorem lifts_avoid
    (inj : ∀ x y, star x = star y → x = y)
    (apart : ∀ x y i z, x ≠ y → opp x y i ≠ star z)
    (pair : ∀ x y z w i k, x ≠ y → z ≠ w →
      opp x y i = opp z w k → x = z ∨ x = w)
    (flip : ∀ x y, J x y → J y x)
    (unique : ∀ x y z, J x y → J x z → y = z)
    (x y z w : V) (xy : J x y) (zw : J z w)
    (diff : x ≠ y) (diff' : z ≠ w)
    (f : F) (mem : InLift star opp x y f) (mem' : InLift star opp z w f) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have xz : x = z → (x = z ∧ y = w) := by
    intro e
    exact ⟨e, unique x y w xy (e.symm ▸ zw)⟩
  have xw : x = w → (x = w ∧ y = z) := by
    intro e
    exact ⟨e, unique x y z xy (e.symm ▸ flip z w zw)⟩
  rcases mem with hx | hy | ⟨i,hi⟩
  · rcases mem' with hz | hw | ⟨k,hk⟩
    · exact .inl (xz (inj x z (hx.symm.trans hz)))
    · exact .inr (xw (inj x w (hx.symm.trans hw)))
    · exact False.elim (apart z w k x diff' (hk.symm.trans hx))
  · rcases mem' with hz | hw | ⟨k,hk⟩
    · have e := inj y z (hy.symm.trans hz)
      exact .inr ⟨unique y x w (flip x y xy) (e.symm ▸ zw), e⟩
    · have e := inj y w (hy.symm.trans hw)
      exact .inl ⟨unique y x z (flip x y xy) (e.symm ▸ flip z w zw), e⟩
    · exact False.elim (apart z w k y diff' (hk.symm.trans hy))
  · rcases mem' with hz | hw | ⟨k,hk⟩
    · exact False.elim (apart x y i z diff (hi.symm.trans hz))
    · exact False.elim (apart x y i w diff (hi.symm.trans hw))
    · rcases pair x y z w i k diff diff' (hi.symm.trans hk) with e | e
      · exact .inl (xz e)
      · exact .inr (xw e)

theorem surviving_rows
    (inc : R → F → Prop)
    (through : ∀ q x, inc q (star x) → ∃ y, x ≠ y ∧ ∀ f, InLift star opp x y f → inc q f)
    (i₀ : I)
    (inj : ∀ x y, star x = star y → x = y)
    (apart : ∀ x y i z, x ≠ y → opp x y i ≠ star z)
    (edge : ∀ x y, J x y → Graph opp H x y)
    (flip : ∀ x y, J x y → J y x)
    (good : NoNew (Graph opp H) J (C star H) Y W)
    (safe : Avoid (Graph opp H) J (C star H) Y W)
    (q : R) (row : ∀ f, inc q f → Updated star opp H J Y W f) :
    (∀ f, inc q f → H f) ∧
    ∀ x y, J x y → ∀ f, inc q f → ¬ InLift star opp x y f := by
  have updated : ∀ x, inc q (star x) → Now (C star H) Y W x := by
    intro x h
    rcases row _ h with ⟨present,kept⟩ | ⟨z,wz,hz⟩
    · exact .inl ⟨present, fun y => kept (.inl ⟨x,y,rfl⟩)⟩
    · exact .inr ((inj x z hz).symm ▸ wz)
  have opposite : ∀ x y i, x ≠ y → inc q (opp x y i) →
      H (opp x y i) ∧ ¬ J x y := by
    intro x y i d h
    rcases row _ h with ⟨present,kept⟩ | ⟨z,_,hz⟩
    · exact ⟨present, fun j => kept (.inr ⟨x,y,i,j,rfl⟩)⟩
    · exact False.elim (apart x y i z d hz)
  have atStar : ∀ x, inc q (star x) → H (star x) ∧ ¬ Used J x := by
    intro x incx
    obtain ⟨y,d,sub⟩ := through q x incx
    have incy := sub _ (.inr (.inl rfl))
    have opps := fun i => opposite x y i d (sub _ (.inr (.inr ⟨i,rfl⟩)))
    have g : Graph opp H x y := ⟨d,fun i => (opps i).1⟩
    have no := (opps i₀).2
    exact ⟨(good x y (updated x incx) (updated y incy) g no).1,
           safe x y (updated x incx) (updated y incy) g no⟩
  constructor
  · intro f h
    rcases row f h with ⟨present,_⟩ | ⟨x,_,e⟩
    · exact present
    · subst f
      exact (atStar x h).1
  · intro x y j f h mem
    rcases mem with hx | hy | ⟨i,hi⟩
    · subst f
      exact (atStar x h).2 ⟨y,j⟩
    · subst f
      exact (atStar y h).2 ⟨x,flip x y j⟩
    · subst f
      exact (opposite x y i (edge x y j).1 h).2 j

#print axioms lift_present
#print axioms lifts_avoid
#print axioms surviving_rows

end Incidence


/-- Cost comparison for one step. The two premises are the number of
remaining faces and the extension of a maximum packing by the lifts.
All counts use integers to keep the gain signed. -/
theorem step (h h' m m' r j y w : Int) (hr : 2 ≤ r)
    (faces : h' = h - y - (r - 1) * j + w)
    (extend : m' + j ≤ m) :
    h - r * m + (j + w - y) ≤ h' - r * m' := by
  have multiplied := Int.mul_le_mul_of_nonneg_left extend (show 0 ≤ r by omega)
  rw [Int.mul_add] at multiplied
  rw [Int.sub_mul, Int.one_mul] at faces
  omega

#print axioms step
end HoleExchanges
