module

public import StarCounts
import all PrivateDirections

@[expose] public section

/-!
# The two genuine private changes

The first step replaces v by q and forces an option x at u.
The other two sequences both start by changing u to p. They use
the newly private rows x and y as their second steps.
-/

namespace PrivateCover
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {k : ℕ}
variable {F M : Finset (Row α)} {u v w p q r x y t : Row α}

/-- Replace the representative u by p. -/
def changeRow (M : Finset (Row α)) (u p : Row α) := insert p (M.erase u)

/-- There is a private row at every current position. -/
def Positive (k : ℕ) (F M : Finset (Row α)) : Prop :=
  ∀ u ∈ M, ∃ p, Private k F M u p

def OneMore (k : ℕ) (F M : Finset (Row α)) : Prop :=
  Positive k F M ∧ ∀ u ∈ M, ∀ p, Private k F M u p → Positive k F (changeRow M u p)

/-- Positivity at distances zero, one and two, using the private
rows of the current packing at each step. -/
def Tested (k : ℕ) (F M : Finset (Row α)) : Prop :=
  Positive k F M ∧ ∀ u ∈ M, ∀ p, Private k F M u p → OneMore k F (changeRow M u p)

/-- The indicated private row is the only one at this position. -/
def Single (k : ℕ) (F M : Finset (Row α)) (u p : Row α) : Prop :=
  Private k F M u p ∧ ∀ t, Private k F M u t → t = p

theorem avoids_ne (su : #u = k) (uv : Avoid k u v) : u ≠ v := by
  rintro rfl
  unfold Avoid at uv
  rw [inter_self] at uv
  omega

private theorem clash (uv : Touch k u v) (bad : Avoid k u v) : False := by
  unfold Touch at uv
  unfold Avoid at bad
  omega

private theorem avoids_of_not_touch (h : ¬Touch k u v) : Avoid k u v := by
  unfold Touch at h
  unfold Avoid
  omega

private theorem freshAt (size : ∀ a ∈ F, #a = k)
    (ht : t ∈ F) (ne : t ≠ u) (ut : Touch k u t)
    (vt : Avoid k v t) (wt : Avoid k w t) : Private k F {u,v,w} u t := by
  have tv := flip vt
  have tw := flip wt
  have tv' := avoids_ne (size _ ht) tv
  have tw' := avoids_ne (size _ ht) tw
  refine ⟨ht,by simp [ne,tv',tw'],ut,?_⟩
  intro z hz zn
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with h | rfl | rfl
  · exact (zn h).elim
  · exact tv
  exact tw

private theorem optionAt (pos : Positive k F {u,v,w}) (uv : u ≠ v) (uw : u ≠ w) :
    ∃ t ∈ F, t ≠ u ∧ Touch k u t ∧ Avoid k v t ∧ Avoid k w t := by
  obtain ⟨t,ht,hn,ut,avoid⟩ := pos u (by simp)
  exact ⟨t,ht,fun h => hn (by simp [h]),ut,flip (avoid v (by simp) uv.symm),
    flip (avoid w (by simp) uw.symm)⟩

private theorem replace_first (uv : u ≠ v) (uw : u ≠ w) (p : Row α) :
    changeRow {u,v,w} u p = {p,v,w} := by
  ext t
  simp only [changeRow,mem_insert,mem_erase,mem_singleton]
  grind

/-- After replacing v by its private row, the new option at u must
also touch v. Otherwise it was already private at u. -/
private theorem replacement (size : ∀ a ∈ F, #a = k)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hp : Single k F {u,v,w} u p) (hq : Private k F {u,v,w} v q)
    (pq : Touch k p q) (test : Tested k F {u,v,w}) :
    ∃ t ∈ F, t ≠ v ∧ Touch k u t ∧ Touch k v t ∧ Avoid k w t ∧ Avoid k q t := by
  have step := (test.2 v (by simp) q hq).1
  have changed : changeRow {u,v,w} v q = {u,q,w} := by
    ext z
    simp only [changeRow,mem_insert,mem_erase,mem_singleton]
    grind
  rw [changed] at step
  have uq : u ≠ q := fun h => hq.2.1 (by simp [← h])
  obtain ⟨t,ht,tu,ut,qt,wt⟩ := optionAt step uq uw
  have tv : t ≠ v := by
    intro he
    subst t
    exact clash hq.2.2.1 (flip qt)
  refine ⟨t,ht,tv,ut,?_,wt,qt⟩
  by_contra hn
  have te := hp.2 t (freshAt size ht tu ut (avoids_of_not_touch hn) wt)
  exact clash pq (te ▸ flip qt)

/-- A fourth row cannot extend an avoiding triple in a family of
packing number at most three. -/
private theorem hit_three (size : ∀ a ∈ F, #a = k)
    (mx : Maximum k F {u,v,w}) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hp : p ∈ F) (hq : q ∈ F) (hr : r ∈ F) (ht : t ∈ F)
    (pq : Avoid k p q) (pr : Avoid k p r) (qr : Avoid k q r) :
    Touch k p t ∨ Touch k q t ∨ Touch k r t := by
  by_contra hn
  have pt := avoids_of_not_touch (show ¬ Touch k p t from fun h => hn (Or.inl h))
  have qt := avoids_of_not_touch (show ¬ Touch k q t from fun h => hn (Or.inr (Or.inl h)))
  have rt := avoids_of_not_touch (show ¬ Touch k r t from fun h => hn (Or.inr (Or.inr h)))
  have qp := flip pq
  have rp := flip pr
  have rq := flip qr
  have tp := flip pt
  have tq := flip qt
  have tr := flip rt
  have sub : ({p,q,r,t} : Finset (Row α)) ⊆ F := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have pk : Packing k {p,q,r,t} := by
    intro a ha b hb ne
    simp only [mem_insert,mem_singleton] at ha hb
    grind
  have bound := mx _ sub pk
  simp [uv,uw,vw,avoids_ne (size _ hp) pq,avoids_ne (size _ hp) pr,
    avoids_ne (size _ hq) qr,avoids_ne (size _ hp) pt,avoids_ne (size _ hq) qt,
    avoids_ne (size _ hr) rt] at bound

private theorem rotate (a b c : Row α) :
    ({a,b,c} : Finset (Row α)) = {c,a,b} := by
  ext
  simp
  tauto

private theorem nextChoice (pv : p ≠ v) (vw : v ≠ w) (t : Row α) :
    changeRow {p,v,w} v t = {w,p,t} := by
  rw [insert_comm p v,replace_first pv.symm vw]
  ext; simp; tauto

private theorem lastChoice (pw : p ≠ w) (vw : v ≠ w) (a : Row α) :
    changeRow {p,v,w} w a = {p,v,a} := by
  rw [rotate p v w,replace_first pw.symm vw.symm,← rotate p v a]

private theorem impossible (size : ∀ a ∈ F, #a = k)
    (hu : u ∈ F) (hv : v ∈ F) (hw : w ∈ F)
    (mx : Maximum k F {u,v,w}) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (au : Avoid k u v) (aw : Avoid k u w) (av : Avoid k v w)
    (hp : Single k F {u,v,w} u p) (hq : Private k F {u,v,w} v q)
    (hr : Single k F {u,v,w} w r) (pr : Touch k p r)
    (test : Tested k F {u,v,w}) (diagram : ForcedRows k u v w p q r x y)
    (first : ∃ t ∈ F, t ≠ v ∧ Touch k u t ∧ Touch k v t ∧ Avoid k w t ∧ Avoid k q t) :
    False := by
  obtain ⟨t,ht,tn,ut,vt,wt,qt⟩ := first
  obtain ⟨rfl,pt⟩ := diagram.first t (size _ ht) ut vt wt qt
  have reached := test.2 u (by simp) p hp.1
  rw [replace_first uv uw] at reached
  have pv : p ≠ v := fun h => hp.1.2.1 (by simp [h])
  have pw : p ≠ w := fun h => hp.1.2.1 (by simp [h])
  have tw := avoids_ne (size _ ht) (flip wt)
  have st1 : Private k F {p,v,w} v t := by
    rw [insert_comm p v]
    exact freshAt size ht tn vt pt wt
  have next := reached.2 v (by simp) t st1
  rw [nextChoice pv vw] at next
  obtain ⟨a,ha,an,wa,pa,ta⟩ := optionAt next pw.symm tw.symm
  have hr' : Single k F {w,u,v} w r := by
    rw [← rotate u v w]
    exact hr
  have owners : Touch k u a ∨ Touch k v a := by
    by_contra hn
    have ua := avoids_of_not_touch (show ¬ Touch k u a from fun h => hn (.inl h))
    have va := avoids_of_not_touch (show ¬ Touch k v a from fun h => hn (.inr h))
    have ar := hr'.2 a (freshAt size ha an wa ua va)
    exact clash pr (ar ▸ pa)
  have other := hit_three size mx uv uw vw hu hq.1 hr.1.1 ha
    (flip (hq.2.2.2 u (by simp) uv)) (flip (hr.1.2.2.2 u (by simp) uw)) diagram.separated
  obtain ⟨rfl,ua,va,ra⟩ := diagram.second a (size _ ha) wa pa ta owners other
  have st2 : Private k F {p,v,w} w a := by
    rw [rotate p v w]
    exact freshAt size ha an wa pa va
  have last := reached.2 w (by simp) a st2
  rw [lastChoice pw vw] at last
  obtain ⟨z,hz,zn,pz,vz,az⟩ := optionAt last pv (avoids_ne (size _ hp.1.1) pa)
  have zu : z ≠ u := fun h => clash ua (h ▸ flip az)
  have zw : z ≠ w := fun h => clash wa (h ▸ flip az)
  have cover := hit_three size mx uv uw vw hu hv hw hz au aw av
  have uz : Touch k u z := by
    by_contra hn
    have wz := (cover.resolve_left hn).resolve_left (fun h => clash h vz)
    have zr := hr'.2 z (freshAt size hz zw wz (avoids_of_not_touch hn) vz)
    exact clash ra (zr ▸ flip az)
  have wz : Touch k w z := by
    by_contra hn
    exact zn (hp.2 z (freshAt size hz zu uz vz (avoids_of_not_touch hn)))
  exact diagram.last z (size _ hz) pz vz az uz wz

/-- In a tested three-position family, two neighbours of a single
cannot have the same added point distinct from the central tip.
The second neighbour must also be single. The first need only
supply the displayed private row. -/
theorem equalTipForbidden (size : ∀ a ∈ F, #a = k)
    (hu : u ∈ F) (hv : v ∈ F) (hw : w ∈ F)
    (mx : Maximum k F {u,v,w}) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (pk : Packing k {u,v,w}) (test : Tested k F {u,v,w})
    (hp : Single k F {u,v,w} u p) (hq : Private k F {u,v,w} v q)
    (hr : Single k F {u,v,w} w r)
    (pq : Touch k p q) (pr : Touch k p r)
    {e f : α} (ep : e ∈ p \ u) (fq : f ∈ q \ v) (fr : f ∈ r \ w) (ef : e ≠ f) : False := by
  have au := pk u (by simp) v (by simp) uv
  have aw := pk u (by simp) w (by simp) uw
  have av := pk v (by simp) w (by simp) vw
  have first := replacement size uv uw vw hp hq pq test
  obtain ⟨t,ht,tn,ut,vt,wt,qt⟩ := first
  have eq1 := (common (size _ ht) ut vt au).1
  have perm : ({u,w,v} : Finset (Row α)) = {u,v,w} := by ext; simp; tauto
  have other := replacement size uw uv vw.symm
    (show Single k F {u,w,v} u p by rw [perm]; exact hp)
    (show Private k F {u,w,v} w r by rw [perm]; exact hr.1)
    pr (by rw [perm]; exact test)
  obtain ⟨z,hz,_,uz,wz,_,_⟩ := other
  have eq2 := (common (size _ hz) uz wz aw).1
  have diff : ¬u ⊆ p := by
    intro hs
    have eq := eq_of_subset_of_card_le hs ((size _ hp.1.1).trans (size _ hu).symm).le
    exact hp.1.2.1 (by simp [← eq])
  obtain ⟨d,du,dp⟩ := not_subset.mp diff
  have hd := mem_sdiff.mpr ⟨du,dp⟩
  have su := size _ hu
  have sv := size _ hv
  have sp := size _ hp.1.1
  have sq := size _ hq.1
  obtain ⟨fu,_,h,c,left⟩ := armForm su sv sp sq eq1 hp.1.2.2.1 hq.2.2.1 pq
    (flip (hq.2.2.2 u (by simp) uv)) (hp.1.2.2.2 v (by simp) uv.symm) hd ep fq ef
  obtain ⟨_,_,i,b,right⟩ := armForm su (size _ hw) sp (size _ hr.1.1) eq2
    hp.1.2.2.1 hr.1.2.2.1 pr (flip (hr.1.2.2.2 u (by simp) uw))
    (hp.1.2.2.2 w (by simp) uw.symm) hd ep fr ef
  obtain ⟨hi,cb⟩ := armSeparation sv av left right
  obtain ⟨x,y,diagram⟩ := starCounts su sp sq hp.1.2.2.1 hd ep fu left right hi cb
  exact impossible size hu hv hw mx uv uw vw au aw av hp hq hr pr test diagram ⟨t,ht,tn,ut,vt,wt,qt⟩

end PrivateCover
