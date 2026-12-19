/-!
A symbolic proof of the matching assertion of Lemma 3 after normalization.
Each owner uses one label for both its omitted point and its outside point.
Other inside and outside labels are fresh. A partner is coded by two triples,
the points omitted inside T and the points used outside T. Membership in each
triple is represented by a predicate. A private choice repeats its one move.
The inputs are the two-pair overlap description of contact and the
normalized interpretation of ownership given in the README.
-/
namespace PrivateSquares

structure Move where
  cut : Nat
  tip : Nat

structure Partner where
  omitted : Nat → Prop
  outside : Nat → Prop

structure Choice where
  owner : Nat
  left : Move
  right : Move

def Choice.has (a : Choice) (m : Move) : Prop :=
  m = a.left ∨ m = a.right

def Choice.square (a : Choice) : Prop :=
  a.left ≠ a.right

def Choice.key (a : Choice) : Partner :=
  ⟨fun x => x = a.owner ∨ x = a.left.cut ∨ x = a.right.cut,
   fun x => x = a.owner ∨ x = a.left.tip ∨ x = a.right.tip⟩

/-- Cross-omission with the same cross-tip is forbidden. The two
moves of a square have distinct cuts and distinct tips. -/
structure Valid (a : Choice) : Prop where
  safe : ∀ m, a.has m → m.cut ≠ m.tip
  cutUnique : ∀ m p, a.has m → a.has p → m.cut = p.cut → m = p
  tipUnique : ∀ m p, a.has m → a.has p → m.tip = p.tip → m = p

/-- A move touches a partner if its two inside omissions and two
outside labels both lie in the corresponding triples of the partner. -/
def Hits (i : Nat) (m : Move) (w : Partner) : Prop :=
  w.omitted i ∧ w.omitted m.cut ∧ w.outside i ∧ w.outside m.tip

/-- If a move of b touches the partner of a, b must use that partner. -/
def Respects (a b : Choice) : Prop :=
  a.square → ∀ n, b.has n → Hits b.owner n a.key →
    b.square ∧ b.key = a.key

def Contact (i j : Nat) (m n : Move) : Prop :=
  (m.cut = j ∧ n.cut = i ∧ m.tip = n.tip) ∨
  (m.tip = j ∧ n.tip = i ∧ m.cut = n.cut)

/-- At distinct owners two unordered pairs of slots can agree only by
crossing. Overlap of size at least one allows a single cross or equal tips
(or equal deletions). A contact needs equality in one pair and overlap in
the other. -/
def PairEqual (i x j y : Nat) : Prop :=
  (i = j ∧ x = y) ∨ (x = j ∧ y = i)

def Overlap (i x j y : Nat) : Prop :=
  i = j ∨ x = j ∨ y = i ∨ x = y

def Touch (i j : Nat) (m n : Move) : Prop :=
  (PairEqual i m.cut j n.cut ∧ Overlap i m.tip j n.tip) ∨
  (PairEqual i m.tip j n.tip ∧ Overlap i m.cut j n.cut)

theorem contact_rule {i j : Nat} {m n : Move} (ne : j ≠ i)
    (sm : m.cut ≠ m.tip) (sn : n.cut ≠ n.tip) :
    Touch i j m n ↔ Contact i j m n := by
  constructor
  · intro touched
    rcases touched with ⟨eq, overlap⟩ | ⟨eq, overlap⟩
    · rcases eq with ⟨e, _⟩ | ⟨mc, nc⟩
      · exact (ne e.symm).elim
      rcases overlap with e | e | e | e
      · exact (ne e.symm).elim
      · exact (sm (mc.trans e.symm)).elim
      · exact (sn (nc.trans e.symm)).elim
      · exact Or.inl ⟨mc, nc, e⟩
    · rcases eq with ⟨e, _⟩ | ⟨mt, nt⟩
      · exact (ne e.symm).elim
      rcases overlap with e | e | e | e
      · exact (ne e.symm).elim
      · exact (sm (e.trans mt.symm)).elim
      · exact (sn (e.trans nt.symm)).elim
      · exact Or.inr ⟨mt, nt, e⟩
  · intro contact
    rcases contact with ⟨mc, nc, e⟩ | ⟨mt, nt, e⟩
    · exact Or.inl ⟨Or.inr ⟨mc, nc⟩, Or.inr (Or.inr (Or.inr e))⟩
    · exact Or.inr ⟨Or.inr ⟨mt, nt⟩, Or.inr (Or.inr (Or.inr e))⟩

def Shared (a b : Choice) : Prop :=
  a.square ∧ b.square ∧ a.key = b.key

def Conflict (a b : Choice) : Prop :=
  Shared a b ∨ ∃ m n, a.has m ∧ b.has n ∧ Contact a.owner b.owner m n

def Cross (a : Choice) (j : Nat) : Prop :=
  a.key.omitted j ∧ a.key.outside j

def Incompatible (a b : Choice) : Prop :=
  Shared a b ∨ ∃ m n, a.has m ∧ b.has n ∧ Touch a.owner b.owner m n

theorem to_conflict {a b : Choice} (va : Valid a) (vb : Valid b)
    (ne : b.owner ≠ a.owner) (bad : Incompatible a b) : Conflict a b := by
  rcases bad with shared | ⟨m, n, hm, hn, touched⟩
  · exact Or.inl shared
  · have contact := (contact_rule ne (va.safe m hm) (vb.safe n hn)).mp touched
    exact Or.inr ⟨m, n, hm, hn, contact⟩

theorem labels {a : Choice} {m : Move} (hm : a.has m) :
    a.key.omitted m.cut ∧ a.key.outside m.tip := by
  rcases hm with rfl | rfl
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

theorem shared_cross {a b : Choice} (h : Shared a b) : Cross a b.owner := by
  unfold Cross
  rw [h.2.2]
  exact ⟨Or.inl rfl, Or.inl rfl⟩

theorem cross_square {a : Choice} {j : Nat}
    (va : Valid a) (ne : j ≠ a.owner) (h : Cross a j) : a.square := by
  intro eq
  have hc : j = a.left.cut := by
    rcases h.1 with h0 | h1 | h2
    · exact (ne h0).elim
    · exact h1
    · exact h2.trans (congrArg Move.cut eq.symm)
  have ht : j = a.left.tip := by
    rcases h.2 with h0 | h1 | h2
    · exact (ne h0).elim
    · exact h1
    · exact h2.trans (congrArg Move.tip eq.symm)
  exact va.safe a.left (Or.inl rfl) (hc.symm.trans ht)

theorem cross_shared {a b : Choice} (va : Valid a) (ne : b.owner ≠ a.owner)
    (ok : Respects a b) (h : Cross a b.owner) (bad : Conflict a b) :
    Shared a b := by
  rcases bad with shared | ⟨m, n, hm, hn, contact⟩
  · exact shared
  have ha := cross_square va ne h
  have touched : Hits b.owner n a.key := by
    rcases contact with ⟨_, nc, tips⟩ | ⟨_, nt, cuts⟩
    · refine ⟨h.1, ?_, h.2, ?_⟩
      · rw [nc]
        exact Or.inl rfl
      · rw [← tips]
        exact (labels hm).2
    · refine ⟨h.1, ?_, h.2, ?_⟩
      · rw [← cuts]
        exact (labels hm).1
      · rw [nt]
        exact Or.inl rfl
  obtain ⟨sq, key⟩ := ok ha n hn touched
  exact ⟨ha, sq, key.symm⟩

theorem move_eq {m p : Move} (cuts : m.cut = p.cut) (tips : m.tip = p.tip) :
    m = p := by
  cases m
  cases p
  cases cuts
  cases tips
  rfl

/-- If b,c are distinct choices of one list, a cannot block both.
Applying the result with the roles reversed gives the matching property. -/
theorem matching_by_codes (a b c : Choice)
    (va : Valid a) (ne : b.owner ≠ a.owner) (same : c.owner = b.owner)
    (ob : Respects a b) (oc : Respects a c)
    (differentMoves : ∀ n, b.has n → c.has n → False)
    (differentPartners : ¬ Shared b c)
    (badB : Conflict a b) (badC : Conflict a c) : False := by
  have cross : ¬ Cross a b.owner := by
    intro both
    have hb := cross_shared va ne ob both badB
    have hc := cross_shared va (by rw [same]; exact ne) oc
      (by rw [same]; exact both) badC
    exact differentPartners ⟨hb.2.1, hc.2.1, hb.2.2.symm.trans hc.2.2⟩
  rcases badB with shared | ⟨m, n, hm, hn, hmn⟩
  · exact cross (shared_cross shared)
  rcases badC with shared | ⟨p, q, hp, hq, hpq⟩
  · exact cross (same ▸ shared_cross shared)
  rw [same] at hpq
  have equal : n = q := by
    rcases hmn with ⟨mc, nc, nt⟩ | ⟨mt, nt, nc⟩ <;>
      rcases hpq with ⟨pc, qc, qt⟩ | ⟨pt, qt, qc⟩
    · have h := va.cutUnique m p hm hp (mc.trans pc.symm)
      exact move_eq (nc.trans qc.symm)
        (nt.symm.trans ((congrArg Move.tip h).trans qt))
    · exact (cross ⟨mc ▸ (labels hm).1, pt ▸ (labels hp).2⟩).elim
    · exact (cross ⟨pc ▸ (labels hp).1, mt ▸ (labels hm).2⟩).elim
    · have h := va.tipUnique m p hm hp (mt.trans pt.symm)
      exact move_eq (nc.symm.trans ((congrArg Move.cut h).trans qc))
        (nt.trans qt.symm)
  exact differentMoves n hn (equal.symm ▸ hq)

theorem matching (a b c : Choice)
    (va : Valid a) (vb : Valid b) (vc : Valid c)
    (ne : b.owner ≠ a.owner) (same : c.owner = b.owner)
    (ob : Respects a b) (oc : Respects a c)
    (differentMoves : ∀ n, b.has n → c.has n → False)
    (differentPartners : ¬ Shared b c)
    (badB : Incompatible a b) (badC : Incompatible a c) : False := by
  exact matching_by_codes a b c va ne same ob oc differentMoves differentPartners
    (to_conflict va vb ne badB)
    (to_conflict va vc (by rw [same]; exact ne) badC)

#print axioms contact_rule
#print axioms matching
end PrivateSquares
