module

public import TripleEdges
import all PrivateDirections

@[expose] public section

/-!
# Activating one endpoint of each edge in rank three

The inactive endpoint pays its exchange pair. It also covers the
internal target that could otherwise be lost at the active endpoint.
-/

namespace PrivateCover
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {F M I A : Finset (Row α)} {P T : Row α → Row α}
variable {u v w t : Row α}

/-- At u buy the base and the extra pair T u. -/
structure PairPlan (I : Finset (Row α)) (P T : Row α → Row α) : Prop where
  size : ∀ u ∈ I, #(T u) = 2
  backup : ∀ u ∈ I, T u = exchangePair u (P u) ∨
    ∃ v ∈ I, ∃ f ∈ u ∩ P u, T u = u.erase f ∧ T v = (u \ P u) ∪ {f}
  direction : ∀ u v, Relevant 3 I P u v →
    (∀ d ∈ dir u v (P u) (P v), T u = u.erase d) ∨
    (∀ d ∈ dir v u (P v) (P u), T v = v.erase d)

private noncomputable def lead (s : Finset (Row α)) : Row α :=
  if h : s.Nonempty then h.choose else ∅

private theorem lead_mem (u v : Row α) : lead {u,v} ∈ ({u,v} : Finset (Row α)) := by
  unfold lead
  split
  next h => exact h.choose_spec
  next h => exact (h ⟨u,by simp⟩).elim

private def wins (I : Finset (Row α)) (P : Row α → Row α) (u v : Row α) :=
  Relevant 3 I P u v ∧ lead {u,v} = u

private theorem orient_pair (size : ∀ a ∈ F, #a = 3) (sub : M ⊆ F) (pk : Packing 3 M)
    (inc : I ⊆ M) (priv : ∀ a ∈ I, Private 3 F M a (P a))
    (unequal : UnequalContacts 3 I P) (u : Row α) :
    ∃ s : Row α, (∀ v, wins I P u v → s = u \ (P v \ v)) ∧
      (¬(∃ v, wins I P u v) → s = exchangePair u (P u)) := by
  by_cases h : ∃ v, wins I P u v
  · obtain ⟨v,hv⟩ := h
    refine ⟨u \ (P v \ v),?_,fun hn => (hn ⟨v,hv⟩).elim⟩
    intro w hw
    rw [tripleMatching size sub pk inc priv unequal hv.1 hw.1]
  exact ⟨exchangePair u (P u),fun v hv => (h ⟨v,hv⟩).elim,fun _ => rfl⟩

/-- The extra purchases for both endpoints are chosen together. -/
theorem triplePlan (size : ∀ a ∈ F, #a = 3) (sub : M ⊆ F) (pk : Packing 3 M)
    (inc : I ⊆ M) (priv : ∀ a ∈ I, Private 3 F M a (P a))
    (unequal : UnequalContacts 3 I P) : ∃ T, PairPlan I P T := by
  choose T swap keep using orient_pair size sub pk inc priv unequal
  have act (u v) (win : wins I P u v) :
      ∃ f ∈ u ∩ P u, T u = u.erase f ∧ T v = (u \ P u) ∪ {f} ∧
        dir u v (P u) (P v) ⊆ {f} := by
    have pay := swap u v win
    obtain ⟨_,f,hf,tip,dir,back⟩ := unequalGeometry size sub inc priv unequal win.1
    have no : ¬∃ w, wins I P v w := by
      rintro ⟨w,hw⟩
      have eq := tripleMatching size sub pk inc priv unequal win.1.swap hw.1
      have own := hw.2
      rw [← eq,pair_comm,win.2] at own
      exact win.1.2.2.1 own
    rw [tip,sdiff_singleton_eq_erase] at pay
    exact ⟨f,hf,pay,(keep v no).trans back,dir⟩
  have arrow (u v) (win : wins I P u v) :
      ∀ d ∈ dir u v (P u) (P v), T u = u.erase d := by
    obtain ⟨f,_,pay,_,dir⟩ := act u v win
    intro d hd
    rw [mem_singleton.mp (dir hd)]
    exact pay
  refine ⟨T,?_,?_,?_⟩
  · intro u hu
    by_cases h : ∃ v, wins I P u v
    · obtain ⟨v,win⟩ := h
      obtain ⟨f,hf,pay,_,_⟩ := act u v win
      rw [pay,card_erase_of_mem (mem_inter.mp hf).1,size _ (sub (inc hu))]
    rw [keep u h]
    exact (privateShape size sub (inc hu) (priv _ hu)).2.1
  · intro u hu
    by_cases h : ∃ v, wins I P u v
    · obtain ⟨v,win⟩ := h
      obtain ⟨f,hf,pay,back,_⟩ := act u v win
      exact Or.inr ⟨v,win.1.2.1,f,hf,pay,back⟩
    exact Or.inl (keep u h)
  intro u v edge
  rcases mem_insert.mp (lead_mem u v) with own|own
  · exact Or.inl (arrow u v ⟨edge,own⟩)
  exact Or.inr (arrow v u ⟨edge.swap,by rw [pair_comm]; exact mem_singleton.mp own⟩)

/-- Even when one endpoint changes its purchase, a missed target
has no contact with the selected private option at any of its owners. -/
theorem tripleMiss (size : ∀ a ∈ F, #a = 3) (sub : M ⊆ F)
    (inc : I ⊆ M) (priv : ∀ a ∈ I, Private 3 F M a (P a))
    (plan : PairPlan I P T) (base : ∀ u ∈ I, u ∩ P u ∈ A)
    (paid : ∀ u ∈ I, T u ∈ A) (miss : ¬Hits A t)
    (hu : u ∈ I) (ut : Touch 3 u t) : Avoid 3 (P u) t := by
  by_contra hn
  have pt : Touch 3 (P u) t := by
    unfold Touch
    unfold Avoid at hn
    omega
  obtain ⟨a,ha,an⟩ := not_subset.mp (show ¬u ∩ P u ⊆ t from
    fun h => miss ⟨_,base u hu,h⟩)
  obtain ⟨au,ap⟩ := mem_inter.mp ha
  have left := omitted (size _ (sub (inc hu))) ut au an
  have right := omitted (size _ (priv _ hu).1) pt ap an
  have del : u \ P u ⊆ t := by
    intro z hz
    obtain ⟨zu,zp⟩ := mem_sdiff.mp hz
    exact left (mem_erase.mpr ⟨fun h => zp (h.symm ▸ ap),zu⟩)
  rcases plan.backup u hu with defaultPay | ⟨v,hv,f,hf,active,backup⟩
  · refine miss ⟨T u,paid _ hu,?_⟩
    rw [defaultPay,exchangePair]
    apply union_subset del
    intro z hz
    obtain ⟨zp,zu⟩ := mem_sdiff.mp hz
    exact right (mem_erase.mpr ⟨fun h => zu (h.symm ▸ au),zp⟩)
  by_cases fa : f = a
  · exact miss ⟨T u,paid _ hu,by rw [active,fa]; exact left⟩
  have ft := left (mem_erase.mpr ⟨fa,(mem_inter.mp hf).1⟩)
  exact miss ⟨T v,paid _ hv,by rw [backup]; exact union_subset del (singleton_subset_iff.mpr ft)⟩

end PrivateCover
